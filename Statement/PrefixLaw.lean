import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Consistent nonnegative bin probabilities without a traversal of the alphabet. -/
set_option autoImplicit false
namespace MinimaxTesting.Prefix
noncomputable section
variable {C : ℕ}

def cdf (w : Weights C) (j : ℕ) : ℝ := ∑ i, if i.val < j then w.val i else 0

theorem increment (w : Weights C) (i : Fin C) :
    cdf w (i.val+1) - cdf w i.val = w.val i := by
  rw [cdf, cdf, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hn : j.val ≠ i.val := fun he => hji (Fin.ext he)
    by_cases h : j.val < i.val
    · simp [h, show j.val < i.val+1 by omega]
    · simp [h, show ¬j.val < i.val+1 by omega]
  · simp

def endpoint (C : ℕ) (δ : ℝ) (a : ℕ → ℝ) (j : ℕ) :=
  (a j + j * (2*δ)) / (1 + C * (2*δ))

def mass (C : ℕ) (δ : ℝ) (a : ℕ → ℝ) (i : Fin C) :=
  endpoint C δ a (i.val+1) - endpoint C δ a i.val

def close (w : Weights C) (δ : ℝ) (a : ℕ → ℝ) : Prop :=
  a 0 = 0 ∧ a C = 1 ∧ ∀ j ≤ C, |a j - cdf w j| ≤ δ

theorem mass_bounds (w : Weights C) {δ : ℝ} (hd : 0 ≤ δ)
    {a : ℕ → ℝ} (ha : close w δ a) (i : Fin C) :
    0 ≤ mass C δ a i ∧ |mass C δ a i - w.val i| ≤ 4*δ + C*(2*δ) * w.val i := by
  have h1 := abs_le.mp (ha.2.2 i.val i.isLt.le)
  have h2 := abs_le.mp (ha.2.2 (i.val+1) i.isLt)
  have hinc := increment w i
  have hw := w.nonnegative i
  have hm : 0 ≤ (C:ℝ)*(2*δ)*w.val i := by positivity
  have hden : 0 < 1 + (C:ℝ)*(2*δ) := by positivity
  have h : 0 ≤ mass C δ a i := by
    unfold mass endpoint
    rw [sub_nonneg, div_le_div_iff_of_pos_right hden, Nat.cast_add, Nat.cast_one]
    linarith
  have hl : w.val i ≤ (1 + (C:ℝ)*(2*δ)) * mass C δ a i ∧
      (1 + (C:ℝ)*(2*δ)) * mass C δ a i ≤ w.val i + 4*δ := by
    unfold mass endpoint
    rw [mul_sub, mul_div_cancel₀ _ hden.ne', mul_div_cancel₀ _ hden.ne',
      Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  have hu : mass C δ a i ≤ w.val i + 4*δ :=
    le_trans (le_mul_of_one_le_left h (by linarith [show 0 ≤ (C:ℝ)*(2*δ) by positivity])) hl.2
  refine ⟨h, abs_le.mpr ⟨?_, by linarith⟩⟩
  by_cases hb : mass C δ a i ≤ w.val i
  · have he := mul_le_mul_of_nonneg_left hb (show 0 ≤ (C:ℝ)*(2*δ) by positivity)
    linarith
  · linarith

def law (w : Weights C) {δ : ℝ} (hd : 0 ≤ δ)
    {a : ℕ → ℝ} (ha : close w δ a) : Weights C where
  val := mass C δ a
  nonnegative i := (mass_bounds w hd ha i).1
  sum_one := by
    let e := endpoint C δ a
    have h : (∑ i : Fin C, mass C δ a i) = e C - e 0 := by
      rw [← Finset.sum_range_sub e C, ← Fin.sum_univ_eq_sum_range]
      rfl
    rw [h]
    unfold e endpoint
    rw [ha.1, ha.2.1, div_self (by positivity)]
    simp

theorem law_error (w : Weights C) {δ : ℝ} (hd : 0 ≤ δ)
    {a : ℕ → ℝ} (ha : close w δ a) :
    (∑ i, |(law w hd ha).val i - w.val i|) ≤ 6 * C * δ := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (mass_bounds w hd ha i).2)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, w.sum_one]
  exact le_of_eq (by ring)

end
end MinimaxTesting.Prefix
