import Statement.FormalRules
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp

/-!
The binary Rényi inequalities use extended nonnegative arithmetic throughout.
A finite moment is not required for the Hölder step.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting

noncomputable section

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem test_holder (hac : P ≪ Q) {f : Ω → ℝ}
    (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
    {a : ℝ} (ha : 1 < a) :
    ENNReal.ofReal (∫ x, f x ∂P) ≤
      (∫⁻ x, (P.rnDeriv Q x) ^ a ∂Q) ^ (1 / a) *
      (ENNReal.ofReal (∫ x, f x ∂Q)) ^ ((a - 1) / a) := by
  have hpq : a.HolderConjugate (a / (a - 1)) := .conjExponent ha
  have hi (R : Measure Ω) [IsProbabilityMeasure R] : Integrable f R :=
    (integrable_const (1 : ℝ)).mono_nonneg hf.aestronglyMeasurable
      (.of_forall h₀) (.of_forall h₁)
  have hn := hf.ennreal_ofReal.aemeasurable (μ := Q)
  rw [ofReal_integral_eq_lintegral_ofReal (hi P) (.of_forall h₀),
    ofReal_integral_eq_lintegral_ofReal (hi Q) (.of_forall h₀),
    ← lintegral_rnDeriv_mul hac hn]
  apply (ENNReal.lintegral_mul_le_Lp_mul_Lq Q hpq
    (Measure.measurable_rnDeriv _ _).aemeasurable hn).trans
  rw [one_div (a / (a - 1)), inv_div]
  apply mul_le_mul_right
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_)
    (div_nonneg hpq.sub_one_pos.le hpq.pos.le)
  exact ENNReal.rpow_le_self_of_le_one
    (by simpa using ENNReal.ofReal_le_ofReal (h₁ x)) hpq.symm.lt.le

theorem coe_ofReal_nonneg {x : ℝ} (h : 0 ≤ x) :
    (↑(ENNReal.ofReal x) : EReal) = ↑x := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left h]

theorem test_forward (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ ∫ x, f x ∂P) (a : Set.Ioi (1 : ℝ)) :
    (↑(s ^ (a.val / (a.val - 1))) : EReal) * ↑(EReal.exp (-(renyi a P Q))) ≤
      ↑(∫ x, f x ∂Q) := by
  have hpq : a.val.HolderConjugate (a.val / (a.val - 1)) := .conjExponent a.property
  have hfQ := integral_nonneg (μ := Q) h₀
  by_cases hac : P ≪ Q
  · rw [← coe_ofReal_nonneg (Real.rpow_nonneg hs₀ _), ← coe_ofReal_nonneg hfQ,
      ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff,
      ← ENNReal.ofReal_rpow_of_nonneg hs₀ hpq.symm.nonneg, EReal.exp_neg, renyi, ite_eq_left hac,
      ← ENNReal.rpow_eq_exp_mul_log]
    have h := ENNReal.rpow_le_rpow
      ((ENNReal.ofReal_le_ofReal hs).trans (test_holder hac hf h₀ h₁ a.property))
      hpq.symm.nonneg
    have h₁' : 1 / a.val * (a.val / (a.val - 1)) = (a.val - 1)⁻¹ := by
      rw [one_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hpq.ne_zero, one_mul]
    have h₂' : (a.val - 1) / a.val * (a.val / (a.val - 1)) = 1 := by
      rw [← inv_div, inv_mul_cancel₀ hpq.symm.ne_zero]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, h₁', h₂', ENNReal.rpow_one, mul_comm] at h
    exact (mul_le_mul_left h _).trans
      (by rw [mul_assoc]; exact (mul_le_mul_right (ENNReal.mul_inv_le_one _) _).trans_eq (mul_one _))
  · simpa [renyi, hac] using (EReal.coe_nonneg.mpr hfQ)

theorem test_reverse (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
    {ε : ℝ} (he : 0 < ε) (hs : (∫ x, f x ∂P) ≤ ε) (a : Set.Ioi (1 : ℝ)) :
    (↑(∫ x, f x ∂Q) : EReal) ≤
      (↑(ε ^ ((a.val - 1) / a.val)) : EReal) *
        ↑(EReal.exp ((↑((a.val - 1) / a.val) : EReal) * renyi a Q P)) := by
  have ha : 0 < a.val - 1 := sub_pos.mpr a.property
  have hp : 0 < a.val := zero_lt_one.trans a.property
  have hb := div_pos ha hp
  by_cases hac : Q ≪ P
  · have hm : (a.val - 1) / a.val * (a.val - 1)⁻¹ = 1 / a.val := by
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ ha.ne']
    rw [← coe_ofReal_nonneg (integral_nonneg (μ := Q) h₀),
      ← coe_ofReal_nonneg (Real.rpow_nonneg he.le _), ← EReal.coe_ennreal_mul,
      EReal.coe_ennreal_le_coe_ennreal_iff, ← ENNReal.ofReal_rpow_of_nonneg he.le hb.le,
      renyi, ite_eq_left hac, ← mul_assoc, ← EReal.coe_mul, hm, ← ENNReal.rpow_eq_exp_mul_log,
      mul_comm]
    exact (test_holder hac hf h₀ h₁ a.property).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hs) hb.le) _)
  · rw [renyi, ite_eq_right hac, EReal.coe_mul_top_of_pos hb, EReal.exp_top, EReal.coe_ennreal_top,
      EReal.coe_mul_top_of_pos (Real.rpow_pos_of_pos he _)]
    exact le_top

theorem DecisionRule.contribution_le {M : ℕ} (K : DecisionRule Ω M) (c : Fin M)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (he : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hs : 1 - (∫ x, K.weight c x ∂P) ≤ ε) (a : Set.Ioi (1 : ℝ)) :
    contribution ε P Q a ≤ ↑(∫ x, K.weight c x ∂Q) := by
  refine max_le (test_forward P Q (K.measurable_weight c) (K.nonnegative c)
    (K.weight_le_one c) (sub_nonneg.mpr he.2) (by linarith) a) ?_
  have hcomp (R : Measure Ω) [IsProbabilityMeasure R] :
      (∫ x, 1 - K.weight c x ∂R) = 1 - (∫ x, K.weight c x ∂R) := by
    rw [integral_sub (integrable_const _) (K.integrable_weight c R)]
    simp
  have hrev := test_reverse P Q (f := fun x => 1 - K.weight c x) (measurable_const.sub (K.measurable_weight c))
    (fun x => sub_nonneg.mpr (K.weight_le_one c x))
    (fun x => sub_le_self _ (K.nonnegative c x)) he.1 ((hcomp P).trans_le hs) a
  rw [hcomp Q] at hrev
  apply EReal.sub_le_of_le_add
  apply le_trans _ (add_le_add le_rfl hrev)
  rw [← EReal.coe_add, add_sub_cancel, EReal.coe_one]

end

end MinimaxTesting
