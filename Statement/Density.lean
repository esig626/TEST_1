module

public import Statement.Exact
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory
open scoped ENNReal

namespace MinimaxTesting.Exact

universe u

/-- The common density integral agrees with the frozen definition for probability
laws. The factor with a negative exponent is infinite at zero. Multiplication
in the nonnegative extended reals gives the correct value at a common zero. -/
public theorem density_formula {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hP : μ.withDensity (fun x => ENNReal.ofReal (p x)) = P)
    (hQ : μ.withDensity (fun x => ENNReal.ofReal (q x)) = Q) (a : Order) :
    let z := ∫⁻ x, (ENNReal.ofReal (p x)) ^ a.val *
      (ENNReal.ofReal (q x)) ^ (1 - a.val) ∂μ
    1 ≤ z ∧ renyi a P Q = (↑((a.val - 1)⁻¹) : EReal) * ENNReal.log z := by
  intro z
  have ha : 1 < a.val := a.property
  have ha0 : 0 < a.val := lt_trans zero_lt_one ha
  have hp' := hp.ennreal_ofReal
  have hq' := hq.ennreal_ofReal
  unfold renyi
  split_ifs with hac
  · -- Identify the integrand without dividing by a possibly zero density.
    have hdP := Measure.rnDeriv_withDensity μ hp'
    have hdQ := Measure.rnDeriv_withDensity μ hq'
    rw [hP] at hdP
    rw [hQ] at hdQ
    have hz : z = ∫⁻ x, (P.rnDeriv Q x) ^ a.val ∂Q := by
      have hi := lintegral_withDensity_eq_lintegral_mul μ hq'
        ((P.measurable_rnDeriv Q).pow_const a.val)
      rw [hQ] at hi
      rw [hi]
      apply lintegral_congr_ae
      filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := μ) hac, hdP, hdQ] with x hr hp₁ hq₁
      simp only [Pi.mul_apply] at hr ⊢
      rw [← hp₁, ← hr, hq₁, ENNReal.mul_rpow_of_nonneg _ _ ha0.le]
      by_cases hzero : ENNReal.ofReal (q x) = 0
      · rw [hzero, ENNReal.zero_rpow_of_pos ha0, mul_zero, zero_mul, zero_mul]
      · rw [mul_assoc, ← ENNReal.rpow_add _ _ hzero ENNReal.ofReal_ne_top,
          add_sub_cancel, ENNReal.rpow_one, mul_comm]
    rw [hz]
    refine ⟨?_, rfl⟩
    -- Hölder with the constant one works even if the power integral is infinite.
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Q
      (Real.HolderConjugate.conjExponent ha) (P.measurable_rnDeriv Q).aemeasurable
      (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
    apply (ENNReal.rpow_le_rpow_iff (one_div_pos.mpr ha0)).mp
    simpa only [Pi.mul_apply, mul_one, Measure.lintegral_rnDeriv hac, measure_univ,
      ENNReal.one_rpow, lintegral_one] using h
  · -- A finite integral would force every Q null set to be P null.
    have hz : z = ∞ := by
      by_contra hfin
      have hlt := ae_lt_top
        ((hp'.pow_const a.val).mul (hq'.pow_const (1 - a.val))) hfin
      apply hac
      intro s hs
      rw [← hQ, measure_eq_zero_iff_ae_notMem, ae_withDensity_iff hq'] at hs
      rw [← hP, measure_eq_zero_iff_ae_notMem, ae_withDensity_iff hp']
      filter_upwards [hs, hlt] with x hx hf
      intro hn
      apply hx
      intro hzero
      have hpos := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hn) ha0.le
      simp only [Pi.mul_apply] at hf
      rw [hzero, ENNReal.zero_rpow_of_neg (sub_neg.mpr ha), ENNReal.mul_top hpos.ne'] at hf
      exact lt_irrefl _ hf
    rw [hz, ENNReal.log_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr
      (inv_pos.mpr (sub_pos.mpr ha)))]
    exact ⟨le_top, rfl⟩

end MinimaxTesting.Exact
