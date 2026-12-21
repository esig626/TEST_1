module

public import Statement

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace MinimaxTesting.Direct

/-- A common dominating measure evaluates the frozen divergence in either direction.
A positive numerator on a denominator-null set forces the integral to be infinite. -/
theorem renyi_energy {X : Type*} [MeasurableSpace X] (a : Set.Ioi (1 : ℝ))
    (μ P Q : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hp : P = μ.withDensity f) (hq : Q = μ.withDensity g) :
    renyi a P Q = (↑((a.val - 1)⁻¹) : EReal) *
      ENNReal.log (∫⁻ x, (f x / g x) ^ (a.val - 1) ∂P) := by
  have ha : 0 < a.val - 1 := sub_pos.mpr a.property
  have hm : Measurable (fun x => (f x / g x) ^ (a.val - 1)) := by fun_prop
  have hP : P ≪ μ := hp ▸ withDensity_absolutelyContinuous μ f
  have hQ : Q ≪ μ := hq ▸ withDensity_absolutelyContinuous μ g
  unfold renyi
  split_ifs with hac
  -- Change the integrating law from P to Q and use the ratio formula Q-almost everywhere.
  · have hf' : P.rnDeriv μ =ᵐ[μ] f := by
      rw [hp]
      exact Measure.rnDeriv_withDensity μ hf
    have hg' : Q.rnDeriv μ =ᵐ[μ] g := by
      rw [hq]
      exact Measure.rnDeriv_withDensity μ hg
    rw [← lintegral_rnDeriv_mul hac hm.aemeasurable]
    congr 2
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_eq_div hP hQ, hQ.ae_eq hf', hQ.ae_eq hg'] with x hx hx' hx''
    rw [hx, hx', hx'']
    have hr := ENNReal.rpow_add_of_nonneg (x := f x / g x) 1 (a.val - 1) zero_le_one ha.le
    rwa [add_sub_cancel, ENNReal.rpow_one] at hr
  -- Finiteness would force every Q-null set to be P-null.
  · have hi : (∫⁻ x, (f x / g x) ^ (a.val - 1) ∂P) = ∞ := by
      by_contra h
      apply hac
      have ht := ae_lt_top hm h
      rw [hp, ae_withDensity_iff hf] at ht
      rw [hp, hq, ← Measure.ae_le_iff_absolutelyContinuous]
      intro s hs
      change ∀ᵐ x ∂μ.withDensity g, x ∈ s at hs
      change ∀ᵐ x ∂μ.withDensity f, x ∈ s
      rw [ae_withDensity_iff hg] at hs
      rw [ae_withDensity_iff hf]
      filter_upwards [ht, hs] with x hx hsx
      intro hfx
      apply hsx
      intro hgx
      apply (hx hfx).ne
      rw [hgx, div_eq_mul_inv, ENNReal.inv_zero, ENNReal.mul_top hfx,
        ENNReal.top_rpow_of_pos ha]
    rw [hi, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr ha)]

end MinimaxTesting.Direct
end
