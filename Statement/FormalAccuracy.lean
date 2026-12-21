import Statement.FormalConverse
import Statement.FormalPosterior

/-!
For order two, the inverse moment times the posterior success of a positive
weight label equals the weight. A scalar square inequality replaces a second
application of Hölder. It is also valid at zero weights.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting

noncomputable section

def orderTwo : Set.Ioi (1 : ℝ) := ⟨2, show (1 : ℝ) < 2 from one_lt_two⟩

theorem coe_toReal_le (u : ℝ≥0∞) : (↑u.toReal : EReal) ≤ ↑u := by
  rw [← coe_ofReal_nonneg ENNReal.toReal_nonneg]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr ENNReal.ofReal_toReal_le

namespace Experiment

universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M) (w : Weights M)

def orderTwoFactor (c : Fin M) : ℝ :=
  (EReal.exp (-(renyi orderTwo (E.sampleLaw c) (E.mixture w)))).toReal

theorem orderTwoFactor_nonneg (c : Fin M) : 0 ≤ E.orderTwoFactor w c := ENNReal.toReal_nonneg

theorem orderTwo_sum {ε : ℝ} (he : ε ∈ E.admissible) :
    (∑ c, (1 - ε) ^ 2 * E.orderTwoFactor w c) ≤ 1 := by
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_finsetSum, EReal.coe_one]
  apply le_trans _ ((le_iSup _ w).trans he.2)
  refine Finset.sum_le_sum fun c _ => ?_
  apply le_trans _ (le_iSup _ orderTwo)
  apply le_trans _ (le_max_left _ _)
  have hq : orderTwo.val / (orderTwo.val - 1) = 2 := by norm_num [orderTwo]
  rw [hq, Real.rpow_two, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (coe_toReal_le _)
    (EReal.coe_nonneg.mpr (sq_nonneg _))

theorem secondMoment_ne_zero (c : Fin M) (hw : 0 < w.val c) : E.secondMoment w c ≠ 0 := by
  have h := test_holder (E.ac_mixture w c hw) (f := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (fun _ => le_rfl) one_lt_two
  simp only [ENNReal.rpow_two] at h
  intro hzero
  unfold secondMoment at hzero
  rw [hzero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at h
  simp at h

theorem posterior_identity (K : DecisionRule (Sample X n) M) (c : Fin M)
    (hK : ∀ᵐ x ∂(E.mixture w), ENNReal.ofReal (K.weight c x) =
      ENNReal.ofReal (w.val c) * (E.sampleLaw c).rnDeriv (E.mixture w) x)
    (hw : 0 < w.val c) :
    E.alpha K c c * E.orderTwoFactor w c = w.val c := by
  have ha := E.posterior_alpha w K c hK hw
  have hfin : E.secondMoment w c ≠ ∞ :=
    (ENNReal.lt_top_of_mul_ne_top_right (ha ▸ ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr hw).ne').ne
  have hf : E.orderTwoFactor w c = ((E.secondMoment w c)⁻¹).toReal := by
    unfold orderTwoFactor renyi
    rw [ite_eq_left (E.ac_mixture w c hw), EReal.exp_neg]
    have hh : (orderTwo.val - 1)⁻¹ = 1 := by norm_num [orderTwo]
    rw [hh, EReal.coe_one, one_mul, ENNReal.exp_log]
    simp only [orderTwo, ENNReal.rpow_two, secondMoment]
  rw [hf, ← ENNReal.toReal_ofReal (E.alpha_mem K c c).1, ha, ← ENNReal.toReal_mul,
    ENNReal.mul_inv_cancel_right (E.secondMoment_ne_zero w c hw) hfin,
    ENNReal.toReal_ofReal hw.le]

theorem orderTwo_lower (s : ℝ) (hs : 0 ≤ s)
    (h : (∑ c, s * E.orderTwoFactor w c) ≤ 1)
    (K : DecisionRule (Sample X n) M)
    (hK : ∀ c, ∀ᵐ x ∂(E.mixture w), ENNReal.ofReal (K.weight c x) =
      ENNReal.ofReal (w.val c) * (E.sampleLaw c).rnDeriv (E.mixture w) x) :
    s ≤ E.weightedSuccess w K := by
  have hlabel (c : Fin M) :
      (2 * s) * w.val c ≤ s * (s * E.orderTwoFactor w c) + w.val c * E.alpha K c c := by
    rcases (w.nonnegative c).eq_or_lt with hw | hw
    · rw [← hw, mul_zero, zero_mul, add_zero]
      exact mul_nonneg hs (mul_nonneg hs (E.orderTwoFactor_nonneg w c))
    · rw [← E.posterior_identity w K c (hK c) hw]
      nlinarith only [mul_nonneg (sq_nonneg (s - E.alpha K c c))
        (E.orderTwoFactor_nonneg w c)]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlabel i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, w.sum_one, mul_one, ← Finset.mul_sum] at ht
  unfold weightedSuccess
  linarith [mul_le_mul_of_nonneg_left h hs]

theorem accuracy : E.mixtureConverse ≥ 1 - Real.sqrt (1 - E.minimaxRisk) := by
  obtain ⟨v, hv⟩ := E.least_favourable
  obtain ⟨K, hK⟩ := E.posterior_rule v
  apply le_csInf (s := E.admissible) ⟨1, E.one_admissible⟩
  intro ε hε
  have h := E.orderTwo_lower v ((1 - ε) ^ 2) (sq_nonneg _) (E.orderTwo_sum v hε) K hK
  linarith [Real.le_sqrt_of_sq_le (h.trans (hv K))]

end Experiment

end

end MinimaxTesting
