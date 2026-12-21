import Statement
import Statement.PowerFourierTransform

/-! The uniform average of the single-observation laws and its bounded densities. -/

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace MinimaxTesting.Experiment
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M)

/-- A common probability built only from the single-observation laws. -/
def meanLaw : ProbabilityMeasure X :=
  ⟨∑ i : Fin M, ENNReal.ofReal (M : ℝ)⁻¹ • (E.R i : Measure X), by
    have hM := E.M_ge_two
    have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    constructor
    simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (inv_pos.mpr hm).le)]
    simp [hm.ne']⟩

theorem ac_meanLaw (i : Fin M) : (E.R i : Measure X) ≪ (E.meanLaw : Measure X) := by
  have hM := E.M_ge_two
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  intro s hs
  change (∑ j : Fin M, ENNReal.ofReal (M : ℝ)⁻¹ • (E.R j : Measure X)) s = 0 at hs
  rw [sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)] at hs
  have ht := hs i (Finset.mem_univ _)
  rw [smul_apply, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm)).ne'

theorem sum_letterDensity_meanLaw :
    ∀ᵐ x ∂(E.meanLaw : Measure X), ∑ i, E.letterDensity E.meanLaw i x = (M : ℝ) := by
  let P := (E.meanLaw : Measure X)
  let q := ENNReal.ofReal (M : ℝ)⁻¹
  let d (i : Fin M) := q • (E.R i : Measure X).rnDeriv P
  have hd (i : Fin M) : Measurable (d i) := (Measure.measurable_rnDeriv _ _).const_smul _
  have hp (i : Fin M) : P.withDensity (d i) = q • (E.R i : Measure X) := by
    unfold d
    rw [withDensity_smul _ (Measure.measurable_rnDeriv _ _),
      Measure.withDensity_rnDeriv_eq _ _ (E.ac_meanLaw i)]
  have hsum : P.withDensity (∑ i, d i) = P := by
    have ht : (∑' i, d i) = ∑ i, d i := tsum_fintype d
    rw [← ht, withDensity_tsum hd, Measure.sum_fintype]
    simp only [hp]
    rfl
  have h1 : ∀ᵐ x ∂P, (∑ i, d i x) = 1 := by
    have hmeas : Measurable (∑ i, d i) := by
      rw [Finset.sum_fn]
      exact Finset.measurable_sum _ (fun i _ => hd i)
    have hr := Measure.rnDeriv_withDensity P hmeas
    rw [hsum] at hr
    simpa only [Filter.EventuallyEq, Finset.sum_apply] using
      hr.symm.trans (Measure.rnDeriv_self P)
  filter_upwards [h1] with x hx
  have htop : ∀ i ∈ Finset.univ, d i x ≠ ∞ :=
    ENNReal.sum_ne_top.mp (hx ▸ ENNReal.one_ne_top)
  have h : (∑ i, (d i x).toReal) = 1 := by
    rw [← ENNReal.toReal_sum htop, hx, ENNReal.toReal_one]
  have hM := E.M_ge_two
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  simp only [d, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, q,
    ENNReal.toReal_ofReal (inv_pos.mpr hm).le, ← Finset.mul_sum] at h
  rw [← div_eq_inv_mul, div_eq_iff hm.ne', one_mul] at h
  exact h

theorem meanLaw_spec :
    (∀ i, (E.R i : Measure X) ≪ (E.meanLaw : Measure X)) ∧
    (∀ᵐ x ∂(E.meanLaw : Measure X), ∀ i, E.letterDensity E.meanLaw i x ≤ (M : ℝ)) := by
  refine ⟨E.ac_meanLaw, ?_⟩
  filter_upwards [E.sum_letterDensity_meanLaw] with x hx i
  exact (Finset.single_le_sum (f := fun j => E.letterDensity E.meanLaw j x)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans hx.le

theorem bounded_dominator :
    ∃ μ : ProbabilityMeasure X, (∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) ∧
      (∀ᵐ x ∂(μ : Measure X), ∀ i, E.letterDensity μ i x ≤ (M : ℝ)) :=
  ⟨E.meanLaw, E.meanLaw_spec⟩

end
end MinimaxTesting.Experiment
