import Statement
import Statement.ShortScan

/-! Realize the trace charge by counting each visited row summand once.
At every intermediate index the running mass is bounded by the row total. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Short
open Resource.Input (scans)
variable {C R : ℕ} {α : Type}

def counted (w : Fin C → ℕ) (j : ℕ) : ℕ × ℕ :=
  ∑ k ∈ Finset.range j, if h : k < C then (w ⟨k,h⟩,1) else (0,0)

theorem counted_eq (w : Fin C → ℕ) (j : ℕ) (h : j ≤ C) :
    counted w j = (Random.accumulated w j,j) := by
  induction j with
  | zero =>
    simp only [counted,Random.accumulated,Finset.range_zero,Finset.sum_empty]
    rfl
  | succ j ih =>
    have he := ih (Nat.le_of_succ_le h)
    have hj : j < C := h
    unfold counted at he ⊢
    rw [Finset.sum_range_succ,he,dite_eq_left hj,(Random.accumulated_spec w).step ⟨j,hj⟩]
    rfl

def Accounting (w : Fin C → ℕ) (s : Trace α) : Prop :=
  ((s.lengths.map fun j => (counted w j).2).sum = s.lengths.sum) ∧
  ∀ j ∈ s.lengths, ∀ k ≤ j, counted w k = (Random.accumulated w k,k) ∧
    (counted w k).1 ≤ Random.accumulated w C

theorem accounting (w : Fin C → ℕ) {s : Trace α} {x : Option α}
    (h : Agrees C R s x) : Accounting w s := by
  constructor
  · have he : (s.lengths.map fun j => (counted w j).2) = s.lengths := by
      refine List.map_congr_left (g := id) (fun j hj => ?_) |>.trans (List.map_id _)
      rw [counted_eq w j (h.2.2.1 j hj)]
      rfl
    rw [he]
  · intro j hj k hk
    have hb := hk.trans (h.2.2.1 j hj)
    refine ⟨counted_eq w k hb,?_⟩
    rw [counted_eq w k hb]
    exact (Random.accumulated_spec w).mono hb le_rfl

end MinimaxTesting.Work.Short
