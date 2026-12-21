import Statement
import Statement.CertificateMean
import Statement.PowerFinite
import Statement.Imports.MeanInequalities

/-! Transferring a numerical separation of risks to the power score. -/

set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting.Agreement
noncomputable section

variable {X : Type*} [MeasurableSpace X] {n M : ℕ}

/-- At exponent M+2 the optimized power score is within 1/M of the unrestricted risk. -/
theorem score_accuracy (E : Experiment X n M) :
    |E.minimaxRisk - E.powerConverse E.meanLaw ((M : ℝ)+2)| ≤ 1 / (M : ℝ) := by
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast E.M_ge_two
  have hp : (1 : ℝ) ≤ M + 2 := by linarith
  obtain ⟨ht, hs, _⟩ := E.powerConverse_bounds E.meanLaw E.ac_meanLaw hp
  obtain ⟨h0, h1⟩ := E.minimaxRisk_mem
  have hpos : 0 ≤ ((M : ℝ) + 2)⁻¹ := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)) hpos (sub_nonneg.mpr h1) zero_le_one
    (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  apply le_trans (b := ((M : ℝ) + 2)⁻¹)
  · nlinarith [mul_nonneg hpos (sub_nonneg.mpr h1)]
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- A single reported number at this distance from the risk misses both targets. -/
theorem misses_both (E : Experiment X n M) (y : ℝ)
    (h : 5 / (4 * (M : ℝ)) < |y - E.minimaxRisk|) :
    1 / (4 * (M : ℝ)) < |y - E.minimaxRisk| ∧
    1 / (4 * (M : ℝ)) < |y - E.powerConverse E.meanLaw ((M : ℝ) + 2)| := by
  have hp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by have := E.M_ge_two; omega)
  have ht := score_accuracy E
  have ha := abs_sub_le y (E.powerConverse E.meanLaw ((M : ℝ) + 2)) E.minimaxRisk
  rw [abs_sub_comm E.minimaxRisk] at ht
  have he : 5 / (4 * (M : ℝ)) = 1 / (4 * (M : ℝ)) + 1 / (M : ℝ) := by field_simp; ring
  constructor <;> linarith [show 0 < 1 / (M : ℝ) by positivity]

end
end MinimaxTesting.Agreement
