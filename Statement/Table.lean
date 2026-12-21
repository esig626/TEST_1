import Statement
import Statement.Convolution

/-! Counted finite loops for the integer pair convolution. The counters
record reads from an external endpoint function, scalar vector writes and
multiply-adds on masses. All table data are stored in vectors. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open Convolution

structure Work (α : Type) where
  out : α
  calls : ℕ
  writes : ℕ
  steps : ℕ

variable {b d n m : ℕ}

/-- Store the first r scalars, accumulating all three counters. -/
def fill (f : Fin b → Work ℕ) : (r : ℕ) → r ≤ b → Work (Vector ℕ r)
  | 0, _ => ⟨#v[],0,0,0⟩
  | r+1, hr =>
    let p := fill f r (Nat.le_of_succ_le hr)
    let x := f ⟨r,hr⟩
    ⟨p.out.push x.out, p.calls+x.calls, p.writes+x.writes+1, p.steps+x.steps⟩

theorem fill_read (f : Fin b → Work ℕ) (r : ℕ) (h : r ≤ b) (i : ℕ) (hi : i < r) :
    (fill f r h).out[i] = (f ⟨i,hi.trans_le h⟩).out := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [fill]
    by_cases he : i = r
    · subst i
      exact Vector.getElem_push_eq
    · have hil : i < r := by omega
      exact (Vector.getElem_push_lt hil).trans (ih _ hil)

theorem fill_cost (f : Fin b → Work ℕ) {c a : ℕ}
    (hf : ∀ i, (f i).calls = c ∧ (f i).writes = 0 ∧ (f i).steps = a)
    (r : ℕ) (h : r ≤ b) :
    let p := fill f r h
    p.calls = r*c ∧ p.writes = r ∧ p.steps = r*a := by
  induction r with
  | zero => simp [fill]
  | succ r ih =>
    obtain ⟨hc,hw,hs⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨hc',hw',hs'⟩ := hf ⟨r,h⟩
    simp only [fill, hc, hw, hs, hc', hw', hs', Nat.succ_mul, add_zero, and_self]

/-- Start with accumulator zero, then multiply and add once per index. -/
def dot (f : Fin b → ℕ × ℕ) : (r : ℕ) → r ≤ b → Work ℕ
  | 0, _ => ⟨0,0,0,0⟩
  | r+1, hr =>
    let p := dot f r (Nat.le_of_succ_le hr)
    let xy := f ⟨r,hr⟩
    ⟨p.out + xy.1 * xy.2,0,0,p.steps+1⟩

theorem dot_cost (f : Fin b → ℕ × ℕ) (r : ℕ) (h : r ≤ b) :
    let p := dot f r h
    p.calls = 0 ∧ p.writes = 0 ∧ p.steps = r := by
  induction r with
  | zero => simp [dot]
  | succ r ih => simp only [dot, (ih (Nat.le_of_succ_le h)).2.2, and_self]

theorem dot_mono (f : Fin b → ℕ × ℕ) {i r : ℕ} (hi : i ≤ r) (hr : r ≤ b) :
    (dot f i (hi.trans hr)).out ≤ (dot f r hr).out := by
  induction r with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; exact le_rfl
  | succ r ih =>
    rcases hi.eq_or_lt with h | h
    · subst i
      exact le_rfl
    · rw [dot]
      exact (ih (Nat.le_of_lt_succ h) (Nat.le_of_succ_le hr)).trans (Nat.le_add_right _ _)

theorem dot_eq (f : Fin b → ℕ × ℕ) (r : ℕ) (h : r ≤ b) :
    (dot f r h).out = ∑ i : Fin r, (f (i.castLE h)).1 * (f (i.castLE h)).2 := by
  induction r with
  | zero => simp [dot]
  | succ r ih =>
    rw [dot, Fin.sum_univ_castSucc]
    exact congrArg (fun a => a + (f ⟨r,h⟩).1 * (f ⟨r,h⟩).2) (ih (Nat.le_of_succ_le h))

/-- Each square array is flattened by the mixed radix equivalence. -/
abbrev slots (a : ℕ) := (a+1)*(a+1)
abbrev Square (a : ℕ) := Vector ℕ (slots a)

def flat {a : ℕ} (x : Bin a) : Fin (slots a) := finProdFinEquiv x

def state {a : ℕ} (x : Bin a) : State := (x.1.val,x.2.val)

def read {a : ℕ} (v : Square a) (x : Bin a) := v[(flat x).val]

def first (a : ℕ) : Work (Square a) :=
  fill (fun i => ⟨if state (finProdFinEquiv.symm i : Bin a) = (0,0)
    then 1 else 0,0,0,0⟩) (slots a) le_rfl

/-- The predecessor of a padded state stays inside the same padded array. -/
def earlier {a : ℕ} (k : Bin d) (x : Bin a) : Bin a :=
  (⟨x.1.val-k.1.val, (Nat.sub_le _ _).trans_lt x.1.isLt⟩,
   ⟨x.2.val-k.2.val, (Nat.sub_le _ _).trans_lt x.2.isLt⟩)

def factors {a : ℕ} (g : Square d) (v : Square a) (x : Bin a) (k : Bin d) : ℕ × ℕ :=
  (read g k, if shift k (prev k (state x)) = state x then read v (earlier k x) else 0)

def cell {a : ℕ} (g : Square d) (v : Square a) (x : Bin a) (r : ℕ) (h : r ≤ slots d) :=
  dot (fun i => factors g v x (finProdFinEquiv.symm i)) r h

def layer {a : ℕ} (g : Square d) (v : Square a) : Work (Square a) :=
  fill (fun i => cell g v (finProdFinEquiv.symm i) (slots d) le_rfl) (slots a) le_rfl

/-- Keep one copy of each row. Evaluate a new row using the most recent one. -/
def build (g : Square d) (a : ℕ) : (m : ℕ) → Work (Vector (Square a) (m+1))
  | 0 =>
    let v := first a
    ⟨#v[v.out],v.calls,v.writes,v.steps⟩
  | m+1 =>
    let p := build g a m
    let v := layer g p.out[m]
    ⟨p.out.push v.out,p.calls+v.calls,p.writes+v.writes,p.steps+v.steps⟩

theorem build_cost (g : Square d) (a m : ℕ) :
    let p := build g a m
    p.calls = 0 ∧ p.writes = (m+1)*slots a ∧ p.steps = m*slots a*slots d := by
  induction m with
  | zero =>
    have hf : (first a).calls = slots a*0 ∧ (first a).writes = slots a ∧
        (first a).steps = slots a*0 :=
      by apply fill_cost; exact fun _ => ⟨rfl,rfl,rfl⟩
    simp [build,hf.1,hf.2.1,hf.2.2]
  | succ m ih =>
    let v := layer g (build g a m).out[m]
    have hv : v.calls = slots a*0 ∧ v.writes = slots a ∧ v.steps = slots a * slots d :=
      fill_cost _ (fun _ => dot_cost _ _ _) _ _
    obtain ⟨hc,hw,hs⟩ := ih
    simp only [build,hc,hw,hs,hv.1,hv.2.1,hv.2.2,v,mul_zero,add_zero,Nat.succ_mul,
      Nat.add_mul,and_self]

end MinimaxTesting.Table
