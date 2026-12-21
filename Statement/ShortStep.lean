import Statement
import Statement.ShortScan
import Statement.IntervalStep

/-! On one backward step, add the counts from the short increment and
the queried letter. Charge one width test per visited row. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Short
open MinimaxTesting.Interval MinimaxTesting.Convolution Tapes
open Resource.Input (scans)

variable {α β : Type} {C d B R : ℕ}

abbrev Run (α : Type) := Result α × ℕ

def Fits (y : Run α) (v : Result α) (q : ℕ) : Prop :=
  y.1 = v ∧ y.2 ≤ q

def following (s : Trace α) (f : α → Run β) : Run β :=
  let t := match s.value with
    | none => ((none,0),0)
    | some i => f i
  (t.1, s.lengths.sum + (s.attempts + 1) + t.2)

def branch (x : Option α) (f : α → Result β) : Result β :=
  match x with
  | none => (none,0)
  | some i => f i

theorem following_spec {s : Trace α} {x : Option α} (h : Agrees C R s x)
    (f : α → Run β) (g : α → Result β) (q : ℕ) (hf : ∀ i, Fits (f i) (g i) q) :
    Fits (following s f) (branch x g) (scans C + (R + 1) + q) := by
  obtain ⟨hv,hb,_,hl⟩ := h
  simp only [Fits,following,hv,branch]
  cases x with
  | none => exact ⟨rfl,Nat.add_le_add (Nat.add_le_add hl (Nat.succ_le_succ hb)) (Nat.zero_le _)⟩
  | some i => exact ⟨(hf i).1,Nat.add_le_add (Nat.add_le_add hl (Nat.succ_le_succ hb)) (hf i).2⟩

private theorem fuel (p : ℕ → ℕ) (t k l r : ℕ) :
    (Random.bisect p t k l r).2.length ≤ k := by
  induction k generalizing l r with
  | zero => simp [Random.bisect]
  | succ k ih =>
    rw [Random.bisect]
    split
    · exact Nat.zero_le _
    · dsimp only
      rw [List.length_cons]
      apply Nat.succ_le_succ
      split <;> exact ih _ _

theorem call_cost (A : ℕ → ℕ) (a : Cache) (l r : ℕ) (x : Random.Tape B R) :
    let y := (call a l r x).run A
    y.1.2 ≤ R ∧ y.2.length ≤ Nat.clog 2 (r-l) := by
  unfold call
  split
  · rename_i h
    have ha := (Random.draw_spec a.total _ R (cut h x)).1
    cases he : (Random.draw a.total _ R (cut h x)).1 with
    | none => simp only [draw,he,Query.run]; exact ⟨ha,Nat.zero_le _⟩
    | some t =>
      simp only [draw,he,search_run]
      exact ⟨ha,fuel _ _ _ _ _⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

def tally (q : Query (Option α)) (A : ℕ → ℕ) : Result α :=
  let s := q.run A
  (s.1,s.2.length)

def letter (C : ℕ) (A : ℕ → ℕ) (a : Cache) (l L : ℕ) (k : Bin d)
    (x : Random.Tape B R) : Run (Bin d × Fin C) :=
  let y := (call a l (l+L) x).run A
  (((index C y.1.1).map fun i => (k,i),y.2.length),y.2.length + (y.1.2 + 1))

def one (C : ℕ) (A : ℕ → ℕ) (a : Bin d → Cache) (l : Bin d → ℕ) (L : ℕ)
    (T : Layer) (m : ℕ) (t : State) (x : Blocks B R) : Run (Bin d × Fin C) :=
  following (choose finProdFinEquiv.symm (weight a T m t) x.1)
    (fun k => letter C A (a k) (l k) L k x.2)

def stepCost (d L R : ℕ) :=
  scans ((d+1)^2) + (R+1) + (Nat.clog 2 L + (R+1))

theorem one_spec (C : ℕ) (A : ℕ → ℕ) (a : Bin d → Cache) (l : Bin d → ℕ) (L : ℕ)
    (T : Layer) (m : ℕ) (t : State) (x : Blocks B R) :
    Fits (one C A a l L T m t x) (tally (step C a l L T m t x) A) (stepCost d L R) := by
  let g := fun k : Bin d =>
    tally ((call (a k) (l k) (l k + L) x.2).map fun y =>
      (index C y.1).map fun i => (k,i)) A
  have he : tally (step C a l L T m t x) A = branch (increment a T m t x.1) g := by
    unfold step branch
    cases increment a T m t x.1 <;> rfl
  rw [he,stepCost,sq]
  apply following_spec (choose_spec finProdFinEquiv.symm (weight a T m t) x.1)
  intro k
  obtain ⟨ha,hl⟩ := call_cost A (a k) (l k) (l k+L) x.2
  rw [Nat.add_sub_cancel_left] at hl
  refine ⟨?_,Nat.add_le_add hl (Nat.succ_le_succ ha)⟩
  simp only [g,tally,letter,Query.run_map]

end MinimaxTesting.Work.Short
