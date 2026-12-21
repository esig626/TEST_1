import Statement
import Statement.RandomSampler

/-! Adaptive queries to an integer CDF oracle. Separate the two endpoints,
which can be saved for repeated calls, from the search on a single tape. -/
set_option autoImplicit false
namespace MinimaxTesting.Interval

/-- An answer is an integer numerator on the input dyadic grid.
The continuation sees just that answer, with no direct oracle access. -/
inductive Query (α : Type)
  | done (out : α)
  | ask (j : ℕ) (next : ℕ → Query α)

variable {α : Type}

/-- Evaluate one path and record all CDF requests, including repeated ones. -/
def Query.run (A : ℕ → ℕ) : Query α → α × List ℕ
  | .done out => (out, [])
  | .ask j next =>
    let s := (next (A j)).run A
    (s.1, j :: s.2)

structure Cache where
  lo : ℕ
  hi : ℕ

/-- Correct both endpoint numerators once. -/
def prepare (l r : ℕ) : Query Cache :=
  .ask l fun a => .ask r fun b => .done ⟨a + 2*l, b + 2*r⟩

def saved (A : ℕ → ℕ) (l r : ℕ) : Cache :=
  ⟨A l + 2*l, A r + 2*r⟩

theorem prepare_spec (A : ℕ → ℕ) (l r : ℕ) :
    (prepare l r).run A = (saved A l r, [l,r]) := by
  simp only [prepare, Query.run, saved]

def Cache.total (a : Cache) := a.hi - a.lo

/-- The search takes an integer threshold and the cached left numerator.
No integral computation occurs at a leaf. -/
def search (lo t : ℕ) (finish : ℕ → α) : ℕ → ℕ → ℕ → Query α
  | 0, l, _ => .done (finish l)
  | k+1, l, r =>
    if r ≤ l+1 then .done (finish l) else
      let m := (l+r)/2
      .ask m fun u => if t < u + 2*m - lo then
        search lo t finish k l m else search lo t finish k m r

def interior (A : ℕ → ℕ) (lo j : ℕ) : ℕ := A j + 2*j - lo

theorem search_run (A : ℕ → ℕ) (lo t : ℕ) (finish : ℕ → α) (k l r : ℕ) :
    (search lo t finish k l r).run A =
      let s := Random.bisect (interior A lo) t k l r
      (finish s.1, s.2) := by
  induction k generalizing l r with
  | zero => simp only [search, Query.run, Random.bisect]
  | succ k ih =>
    by_cases he : r ≤ l+1
    · simp only [search, he, ite_true, Query.run, Random.bisect]
    by_cases ht : t < interior A lo ((l+r)/2)
    · simp only [search, ite_eq_right he, Query.run, Random.bisect, ite_eq_left ht,
        show t < A ((l+r)/2) + 2*((l+r)/2) - lo from ht, ite_true, ih]
    · simp only [search, ite_eq_right he, Query.run, Random.bisect, ite_eq_right ht,
        show ¬t < A ((l+r)/2) + 2*((l+r)/2) - lo from ht, ite_false, ih]

/-- Return the absolute code and the number of trials. The total is read
from the cache. Rejection makes no further CDF requests. -/
def draw {b R : ℕ} (a : Cache) (l r : ℕ) (x : Random.Tape b R) :
    Query (Option ℕ × ℕ) :=
  let s := Random.draw a.total b R x
  match s.1 with
  | none => .done (none, s.2)
  | some t => search a.lo t (fun j => (some j, s.2)) (Nat.clog 2 (r-l)) l r

/-- Only the specification needs a prefix on the full alphabet. -/
def clipped (A : ℕ → ℕ) (l r j : ℕ) : ℕ :=
  interior A (saved A l r).lo (min r (max l j))

variable {A : ℕ → ℕ} {l r C b R : ℕ} {u : Fin C → ℕ}

theorem clipped_eq (A : ℕ → ℕ) {j : ℕ} (hl : l ≤ j) (hr : j ≤ r) :
    clipped A l r j = interior A (saved A l r).lo j := by
  rw [clipped, max_eq_right hl, min_eq_right hr]

theorem clipped_total (A : ℕ → ℕ) (l : ℕ) (hr : r ≤ C) :
    clipped A l r C = (saved A l r).total := by
  rw [clipped, min_eq_left (hr.trans (le_max_right _ _))]
  rfl

theorem locate (hl : l ≤ r) (hr : r ≤ C) (hp : Random.IsPrefix u (clipped A l r))
    {t : ℕ} (ht : t < (saved A l r).total) :
    let s := Random.bisect (interior A (saved A l r).lo) t (Nat.clog 2 (r-l)) l r
    s.1 = (Random.lookup (clipped A l r) C t).1 ∧
      s.2.length ≤ Nat.clog 2 (r-l) ∧ ∀ j ∈ s.2, l < j ∧ j < r := by
  have hlt : l < r := by
    rcases hl.eq_or_lt with he | h
    · subst r
      simp [saved, Cache.total] at ht
    exact h
  have hw := Nat.le_pow_clog (by decide : 1 < 2) (r-l)
  have h0 : interior A (saved A l r).lo l ≤ t := by simp [interior, saved]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := Random.bisect_spec (k := Nat.clog 2 (r-l))
    (by omega : r ≤ l + 2^Nat.clog 2 (r-l)) h0
    (show t < interior A (saved A l r).lo r from ht) hlt
  refine ⟨(Random.lookup_eq hp ⟨_,h2.trans_le hr⟩ ?_ ?_).symm, h5, h6⟩
  · rw [clipped_eq A h1 h2.le]
    exact h3
  · rw [clipped_eq A (h1.trans (Nat.le_succ _)) h2]
    exact h4

/-- Pointwise agreement with full-alphabet T18 sampling, including both
rejection and trial count. Only strictly interior queries appear here. -/
theorem draw_spec (hl : l ≤ r) (hr : r ≤ C) (hp : Random.IsPrefix u (clipped A l r))
    (x : Random.Tape b R) :
    let s := (draw (saved A l r) l r x).run A
    let y := Random.sample C (clipped A l r) b R x
    s.1 = (y.value, y.blocks) ∧ s.2.length ≤ Nat.clog 2 (r-l) ∧
      (∀ j ∈ s.2, l < j ∧ j < r) ∧ (y.value = none → s.2 = []) := by
  have ht := (Random.draw_spec (saved A l r).total b R x).2.2.2
  cases he : (Random.draw (saved A l r).total b R x).1 with
  | none =>
    simp [draw, Random.sample, clipped_total A l hr, he, Query.run]
  | some t =>
    obtain ⟨hi,hb,hj⟩ := locate hl hr hp (ht t he)
    simp only [draw, Random.sample, clipped_total A l hr, he, search_run]
    exact ⟨congrArg (fun j => (some j, _)) hi, hb, hj, by simp⟩

end MinimaxTesting.Interval
