import Statement
import Statement.Imports.LinearArithmetic

/-! Basic properties of the frozen rules, risks and mixtures. -/

set_option autoImplicit false

open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting

noncomputable section

universe u
variable {Ω X : Type u} [MeasurableSpace Ω] [MeasurableSpace X] {n M : ℕ}

namespace DecisionRule

variable (K : DecisionRule Ω M)

theorem weight_le_one (c : Fin M) (x : Ω) : K.weight c x ≤ 1 := by
  calc
    _ ≤ ∑ d, K.weight d x :=
      Finset.single_le_sum (f := fun d => K.weight d x)
        (fun d _ => K.nonnegative d x) (Finset.mem_univ c)
    _ = _ := K.sum_one x

theorem integrable_weight (c : Fin M) (P : Measure Ω) [IsFiniteMeasure P] :
    Integrable (K.weight c) P :=
  (integrable_const (1 : ℝ)).mono_nonneg (K.measurable_weight c).aestronglyMeasurable
    (.of_forall (K.nonnegative c)) (.of_forall (K.weight_le_one c))

theorem integral_sum (P : Measure Ω) [IsProbabilityMeasure P] :
    (∑ c, ∫ x, K.weight c x ∂P) = 1 := by
  rw [← integral_finsetSum _ (fun c _ => K.integrable_weight c P)]
  exact integral_eq_const (.of_forall K.sum_one)

theorem integral_mem (c : Fin M) (P : Measure Ω) [IsProbabilityMeasure P] :
    (∫ x, K.weight c x ∂P) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (K.nonnegative c), ?_⟩
  calc
    _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
      integral_mono (K.integrable_weight c P) (integrable_const _) (K.weight_le_one c)
    _ = _ := integral_eq_const (.of_forall fun _ => rfl)

def fixed (c : Fin M) : DecisionRule Ω M where
  weight d _ := if d = c then 1 else 0
  measurable_weight _ := measurable_const
  nonnegative _ _ := by split <;> simp
  sum_one _ := by simp

def combine (L : DecisionRule Ω M) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    DecisionRule Ω M where
  weight c x := a * K.weight c x + b * L.weight c x
  measurable_weight c := (measurable_const.mul (K.measurable_weight c)).add
    (measurable_const.mul (L.measurable_weight c))
  nonnegative c x := add_nonneg (mul_nonneg ha (K.nonnegative c x))
    (mul_nonneg hb (L.nonnegative c x))
  sum_one x := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      K.sum_one, L.sum_one, mul_one, mul_one, hab]

theorem integral_combine (L : DecisionRule Ω M) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (c : Fin M)
    (P : Measure Ω) [IsFiniteMeasure P] :
    (∫ x, (K.combine L a b ha hb hab).weight c x ∂P) =
      a * (∫ x, K.weight c x ∂P) + b * (∫ x, L.weight c x ∂P) := by
  simp only [combine]
  rw [integral_add ((K.integrable_weight c P).const_mul a)
    ((L.integrable_weight c P).const_mul b), integral_const_mul, integral_const_mul]

end DecisionRule

namespace Experiment

variable (E : Experiment X n M)

instance isProbabilityMeasure_sampleLaw (c : Fin M) : IsProbabilityMeasure (E.sampleLaw c) := by
  unfold sampleLaw
  infer_instance

instance isProbabilityMeasure_mixture (w : Weights M) : IsProbabilityMeasure (E.mixture w) := by
  constructor
  simp only [mixture, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => w.nonnegative i), w.sum_one, ENNReal.ofReal_one]

theorem errors_nonempty : (Set.range E.globalError).Nonempty := by
  obtain ⟨c, _⟩ := E.labelsNonempty
  exact ⟨_, Set.mem_range_self (f := E.globalError) (DecisionRule.fixed c)⟩

variable (K : DecisionRule (Sample X n) M)

theorem alpha_mem (c d : Fin M) : E.alpha K c d ∈ Set.Icc (0 : ℝ) 1 :=
  K.integral_mem c (E.sampleLaw d)

theorem error_eq_sub (c : Fin M) :
    (∑ d ∈ (Finset.univ : Finset (Fin M)).erase c, E.alpha K d c) = 1 - E.alpha K c c := by
  rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  exact K.integral_sum (E.sampleLaw c)

theorem globalError_eq :
    E.globalError K = Finset.univ.sup' E.labelsNonempty fun c => 1 - E.alpha K c c := by
  simp only [globalError, E.error_eq_sub K]

theorem error_le_global (c : Fin M) : 1 - E.alpha K c c ≤ E.globalError K := by
  rw [globalError_eq]
  exact Finset.le_sup' (fun d => 1 - E.alpha K d d) (Finset.mem_univ c)

theorem globalError_mem : E.globalError K ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨c, _⟩ := E.labelsNonempty
  refine ⟨(sub_nonneg.mpr (E.alpha_mem K c c).2).trans (E.error_le_global K c), ?_⟩
  rw [globalError_eq, Finset.sup'_le_iff]
  exact fun d _ => sub_le_self _ (E.alpha_mem K d d).1

theorem minimaxRisk_le_global : E.minimaxRisk ≤ E.globalError K := by
  apply csInf_le _ (Set.mem_range_self K)
  refine ⟨0, ?_⟩
  rintro _ ⟨L, rfl⟩
  exact (E.globalError_mem L).1

theorem minimaxRisk_mem : E.minimaxRisk ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · apply le_csInf E.errors_nonempty
    rintro _ ⟨L, rfl⟩
    exact (E.globalError_mem L).1
  · obtain ⟨c, _⟩ := E.labelsNonempty
    exact (E.minimaxRisk_le_global (DecisionRule.fixed c)).trans
      (E.globalError_mem (DecisionRule.fixed c)).2

theorem sqrt_accuracy :
    1 - Real.sqrt (1 - E.minimaxRisk) ≥ E.minimaxRisk / 2 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr E.minimaxRisk_mem.2)
  nlinarith [sq_nonneg (1 - Real.sqrt (1 - E.minimaxRisk))]

end Experiment

end

end MinimaxTesting
