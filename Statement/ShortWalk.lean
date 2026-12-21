import Statement
import Statement.ShortStep
import Statement.WorkWord

/-! Sum the charges along exactly the visited branches of the backward
walk. The last attempted row contributes even if the word is rejected. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Short
open MinimaxTesting.Interval MinimaxTesting.Convolution Counts
open Resource.Input (scans)

variable {d B R n : ℕ}

def path (C : ℕ) (A : ℕ → ℕ) (a : Bin d → Cache) (l : Bin d → ℕ) (L : ℕ)
    (T : Layer) : (n : ℕ) → State → Paths n B R → Run (Fin n → Fin C)
  | 0, _, _ => ((some default,0),0)
  | n+1, t, x =>
    let s := one C A a l L T n t (x 0)
    match s.1.1 with
    | none => ((none,s.1.2),s.2)
    | some z =>
      let u := path C A a l L T n (prev z.1 t) (fun i => x i.succ)
      ((u.1.1.map (Fin.cons z.2),s.1.2 + u.1.2),s.2 + u.2)

theorem path_spec (C : ℕ) (A : ℕ → ℕ) (a : Bin d → Cache) (l : Bin d → ℕ) (L : ℕ)
    (T : Layer) (n : ℕ) (t : State) (x : Paths n B R) :
    Fits (path C A a l L T n t x) (tally (walk C a l L T n t x) A) (n*stepCost d L R) := by
  induction n generalizing t with
  | zero => simp [Fits,path,tally,walk,Query.run]
  | succ n ih =>
    obtain ⟨he,hb⟩ := one_spec C A a l L T n t (x 0)
    rw [path,walk,Nat.succ_mul,Nat.add_comm (n * stepCost d L R)]
    simp only [Fits,he,tally,Query.run_bind,List.length_append]
    cases hy : ((step C a l L T n t (x 0)).run A).1 with
    | none =>
      simp only [Query.run,List.length_nil,add_zero]
      exact ⟨trivial,hb.trans (Nat.le_add_right _ _)⟩
    | some z =>
      obtain ⟨hv,hu⟩ := ih (prev z.1 t) (fun i => x i.succ)
      simp only [hv,tally,Query.run_map]
      exact ⟨trivial,Nat.add_le_add hb hu⟩

def measuredWord (M : ℕ) (g : Table.Prepared d n) (A : ℕ → ℕ)
    (x : WordBits n B R) : Run (Fin n → Fin ((d+2)^M)) :=
  following (choose finProdFinEquiv.symm g.weight x.1) fun t =>
    path ((d+2)^M) A (Table.cached g.cache) (left M) (width M d)
      (Table.extended g.cache) n (Table.state t) x.2

def wordCost (M d n R : ℕ) :=
  scans ((n*d+1)^2) + (R+1) + n*stepCost d (width M d) R

theorem word_spec (M : ℕ) (g : Table.Prepared d n) (A : ℕ → ℕ) (x : WordBits n B R) :
    Fits (measuredWord M g A x) (word M g A x) (wordCost M d n R) := by
  rw [wordCost,sq]
  exact following_spec (choose_spec finProdFinEquiv.symm g.weight x.1) _
    (fun t => tally (walk ((d+2)^M) (Table.cached g.cache) (left M) (width M d)
      (Table.extended g.cache) n (Table.state t) x.2) A) _
    (fun t => path_spec _ _ _ _ _ _ _ _ _)

end MinimaxTesting.Work.Short
