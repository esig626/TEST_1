import Statement
import Statement.RandomSampler

/-! Adaptive composition of bounded samplers. A failure anywhere contributes zero
to the test. No conditioning on success of the entire tree is needed. -/
set_option autoImplicit false
namespace MinimaxTesting.Random
open Finset
noncomputable section

variable {C b R H : ℕ} {w : Fin C → ℕ} {p : ℕ → ℕ} {δ : ℝ}

/-- Unconditional branch probabilities with a failure outcome omitted. -/
structure Submass (δ : ℝ) {C : ℕ} (u : Weights C) (v : Fin C → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ v i
  le : ∀ i, v i ≤ u.val i
  deficit : 1 - ∑ i, v i ≤ δ

def idealLaw (h : IsPrefix w p) (hT : 0 < p C) : Weights C where
  val i := (w i : ℝ) / p C
  nonnegative _ := by positivity
  sum_one := by
    rw [← sum_div, ← Nat.cast_sum, ← h.total, div_self (by positivity)]

def subLaw (C : ℕ) (p : ℕ → ℕ) (b R : ℕ) (i : Fin C) : ℝ :=
  (hits C p b R (some i.val) : ℝ) / Fintype.card (Tape b R)

/-- The tape counts give the local hypotheses of the tree bound. -/
theorem subLaw_spec (h : IsPrefix w p) (hT : 0 < p C)
    (hb : p C ≤ 2^b) (hb' : 2^b ≤ 2*p C) (R : ℕ) :
    Submass (1 / 2^R) (idealLaw h hT) (subLaw C p b R) := by
  let α := (accepted C p b R : ℝ) / Fintype.card (Tape b R)
  have ea : 1 - α = (hits C p b R none : ℝ) / Fintype.card (Tape b R) := by
    have e : hits C p b R none + accepted C p b R = Fintype.card (Tape b R) := by
      rw [hits_none h hb, accepted_eq h hb, tape_size, ← draw_partition hb]
    have hp : 0 < (Fintype.card (Tape b R) : ℝ) := by rw [tape_size]; positivity
    apply sub_eq_iff_eq_add.mpr
    unfold α
    rw [← add_div, ← Nat.cast_add, e, div_self hp.ne']
  have he (i : Fin C) : subLaw C p b R i = α * (idealLaw h hT).val i := by
    unfold subLaw α
    rw [hits_some h hb, accepted_eq h hb, Nat.cast_mul, Nat.cast_mul]
    change _ = _ * ((w i : ℝ) / p C)
    rw [div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ (by positivity)]
  have hu : α ≤ 1 := sub_nonneg.mp (ea.symm ▸ (by positivity :
    0 ≤ (hits C p b R none : ℝ) / Fintype.card (Tape b R)))
  refine ⟨fun i => by unfold subLaw; positivity, ?_, ?_⟩
  · intro i
    rw [he]
    exact mul_le_of_le_one_left ((idealLaw h hT).nonnegative i) hu
  · simp_rw [he]
    rw [← mul_sum, (idealLaw h hT).sum_one, mul_one, ea]
    exact failure h hb hb' R

/-- Branching, weights and continuation can all depend on previous outcomes.
Leaves may occur early. Their values represent any test in the unit interval. -/
inductive Tree (δ : ℝ) : ℕ → Type
  | tip {H : ℕ} (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) : Tree δ H
  | node {H C : ℕ} (u : Weights C) (v : Fin C → ℝ) (hv : Submass δ u v)
      (next : Fin C → Tree δ H) : Tree δ (H+1)

def Tree.ideal : {H : ℕ} → Tree δ H → ℝ
  | _, .tip z _ _ => z
  | _, .node u _ _ next => ∑ i, u.val i * (next i).ideal

def Tree.capped : {H : ℕ} → Tree δ H → ℝ
  | _, .tip z _ _ => z
  | _, .node _ v _ next => ∑ i, v i * (next i).capped

/-- Apply to the indicator of a good event to bound the probability of failure
or a bad output by the ideal bad probability plus `H * δ`. -/
theorem tree_bound (hδ : 0 ≤ δ) (t : Tree δ H) :
    0 ≤ t.capped ∧ t.capped ≤ t.ideal ∧ t.ideal ≤ 1 ∧
    t.ideal - t.capped ≤ H * δ := by
  induction t with
  | tip z hz hz' => exact ⟨hz, le_rfl, hz', by simp [Tree.ideal, Tree.capped]; positivity⟩
  | @node H C u v hv next ih =>
    simp only [Tree.ideal, Tree.capped]
    refine ⟨sum_nonneg fun i _ => mul_nonneg (hv.nonneg i) (ih i).1, ?_, ?_, ?_⟩
    · exact sum_le_sum fun i _ =>
        mul_le_mul (hv.le i) (ih i).2.1 (ih i).1 (u.nonnegative i)
    · exact (sum_le_sum fun i _ =>
        mul_le_of_le_one_right (u.nonnegative i) (ih i).2.2.1).trans_eq u.sum_one
    · rw [← sum_sub_distrib]
      calc
        _ ≤ ∑ i, ((u.val i - v i) + u.val i * (H * δ)) := by
          refine sum_le_sum fun i _ => ?_
          have h1 := mul_le_of_le_one_right (sub_nonneg.mpr (hv.le i))
            ((ih i).2.1.trans (ih i).2.2.1)
          have h2 := mul_le_mul_of_nonneg_left (ih i).2.2.2 (u.nonnegative i)
          linarith
        _ ≤ _ := by
          rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, u.sum_one, one_mul, Nat.cast_succ]
          linarith [hv.deficit]

end
end MinimaxTesting.Random
