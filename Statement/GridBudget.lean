import Statement
import Statement.DensityIntegral

/-! An explicit grid of polynomially many levels with dyadic cutoff. -/
set_option autoImplicit false
namespace MinimaxTesting.Power
noncomputable section

def ratio (J : ℕ) : ℝ := (1 + (J : ℝ)⁻¹)⁻¹

theorem grid_budget {J : ℕ} (hJ : 0 < J) (n b : ℕ) :
    ratio J ∈ Set.Icc (0 : ℝ) 1 ∧
    1 - (n:ℝ)/J ≤ ratio J ^ n ∧ ratio J ^ (J*b) ≤ (1/2 : ℝ)^b := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  let x := (J:ℝ)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have ht : 0 < 1+x := by positivity
  have hu : ratio J ≤ 1 := (inv_le_one₀ ht).mpr (by linarith)
  have h0 : 0 < ratio J := inv_pos.mpr ht
  have hl : 1 - x ≤ ratio J := by
    change 1 - x ≤ (1+x)⁻¹
    rw [← one_div, le_div_iff₀ ht]
    nlinarith [sq_nonneg x]
  refine ⟨⟨h0.le,hu⟩, ?_, ?_⟩
  · have h := one_add_mul_le_pow (show -2 ≤ ratio J - 1 by linarith) n
    rw [add_sub_cancel] at h
    rw [div_eq_mul_inv]
    change 1 - (n:ℝ)*x ≤ _
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]
  · have hb : (2:ℝ) ≤ (1+x)^J := by
      have he : (J:ℝ)*x = 1 := mul_inv_cancel₀ hj.ne'
      exact le_trans (by linarith) (one_add_mul_le_pow (show -2 ≤ x by linarith) J)
    have ha : ratio J ^ J ≤ (1/2 : ℝ) := by
      change (1+x)⁻¹ ^ J ≤ 1/2
      rw [inv_pow, one_div]
      exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr hb
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg h0.le J) ha b

end
end MinimaxTesting.Power
