import Statement
import Statement.MaskExpansion
import Statement.Imports.ChooseCast

/-! Binomial weights for the word mask construction at arbitrary sample sizes. -/

set_option autoImplicit false
open Finset
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

/-- Each single observation is informative with probability 1/(2n). -/
def rate (n : ℕ) : ℝ := 1 / (2 * (n : ℝ))

theorem rate_half (n : ℕ) (hn : 2 ≤ n) : rate n ≤ 1 / 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem rate_mem (n : ℕ) (hn : 2 ≤ n) : rate n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold rate; positivity, (rate_half n hn).trans (by norm_num)⟩

theorem two_draws {n : ℕ} (hn : 2 ≤ n) :
    1/32 ≤ Mask.bin (1-rate n) (rate n) n 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hr := rate_mem n hn
  have hb : 1 / 2 ≤ (1-rate n)^(n-2) := by
    apply le_trans (b := (1-rate n)^n)
    · rw [sub_eq_add_neg]
      apply le_trans _ (one_add_mul_le_pow (show -2 ≤ -rate n by linarith [hr.2]) n)
      unfold rate
      field_simp
      norm_num
    · exact pow_le_pow_of_le_one (sub_nonneg.mpr hr.2) (sub_le_self _ hr.1) (Nat.sub_le _ _)
  have hc : 1/16 ≤ (n.choose 2 : ℝ) * (rate n)^2 := by
    rw [Nat.cast_choose_two, rate]
    field_simp
    nlinarith
  rw [Mask.bin, mul_right_comm]
  exact (show (1:ℝ)/32 = (1/16) * (1/2) by norm_num).le.trans
    (mul_le_mul hc hb (by norm_num) (by positivity))

private theorem weight_pos (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    0 ≤ Mask.bin (1-ρ) ρ n j := by
  have h := sub_nonneg.mpr hρ.2
  have := hρ.1
  unfold Mask.bin
  positivity

private theorem third_mass (m : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) :
    (∑ l ∈ range m, Mask.bin (1-ρ) ρ (m+2) (l+3)) ≤ 1 := by
  have h : (∑ l ∈ range (m+2+1), Mask.bin (1-ρ) ρ (m+2) l) = 1 := by
    have he := add_pow ρ (1-ρ) (m+2)
    rw [add_sub_cancel, one_pow] at he
    apply Eq.trans _ he.symm
    refine sum_congr rfl fun i _ => ?_
    unfold Mask.bin
    ring
  rw [sum_range_succ', sum_range_succ', sum_range_succ'] at h
  linarith [weight_pos (m+2) hρ 0, weight_pos (m+2) hρ 1, weight_pos (m+2) hρ 2]

theorem scaled_two {n : ℕ} (hn : 2 ≤ n) {q : ℕ} (hq : 0 < q) :
    1 / (32 * (q:ℝ)^2) ≤ Mask.bin (1-rate n) (rate n / q) n 2 := by
  have hp : 0 < (q:ℝ) := by positivity
  have he : Mask.bin (1-rate n) (rate n / q) n 2 =
      Mask.bin (1-rate n) (rate n) n 2 / (q:ℝ)^2 := by
    rw [Mask.bin, Mask.bin, div_pow, mul_div_assoc]
  rw [he, ← div_div]
  exact div_le_div_of_nonneg_right (two_draws hn) (by positivity)

/-- The bound needs only a unit bound on each high-order expected gap. -/
theorem tail_bound (m : ℕ) {q : ℕ} (hq : 0 < q) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (g : ℕ → ℝ) (hg : ∀ l, g (l+3) ∈ Set.Icc (0:ℝ) 1) :
    (∑ l ∈ range m, Mask.bin (1-ρ) (ρ / q) (m+2) (l+3) * g (l+3)) ∈
      Set.Icc (0:ℝ) (1 / (q:ℝ)^3) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have he (l : ℕ) : Mask.bin (1-ρ) (ρ / q) (m+2) (l+3) =
      Mask.bin (1-ρ) ρ (m+2) (l+3) / (q:ℝ)^(l+3) := by
    rw [Mask.bin, Mask.bin, div_pow, mul_div_assoc]
  simp_rw [he]
  constructor
  · exact sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (weight_pos _ hρ _) (by positivity)) (hg i).1
  · apply le_trans _ (div_le_div_of_nonneg_right (third_mass m hρ) (by positivity :
        0 ≤ (q:ℝ)^3))
    rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_of_le_one_right (div_nonneg (weight_pos _ hρ _) (by positivity))
      (hg i).2).trans ?_
    exact div_le_div_of_nonneg_left (weight_pos _ hρ _) (by positivity)
      (pow_le_pow_right₀ hp (by omega))

end
end MinimaxTesting.Agreement
