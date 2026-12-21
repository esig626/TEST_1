import Statement
import Statement.PowerFourierTransform
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
The Fourier expression with a specified elementary cutoff.
Its score and converse agree with those in Statement.PowerFourierTransform.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff

namespace MinimaxTesting
noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {M n : ℕ}

namespace Power

/-- A fixed scalar transition applied to a sum of M squares. -/
def explicitCutoff (r : ℝ) (y : LogVector M) : ℝ :=
  Real.smoothTransition (r - ∑ i, (y i) ^ 2)

/-- The transition uses two evaluations of the displayed piecewise exponential. -/
theorem explicitCutoff_formula (r : ℝ) (y : LogVector M) :
    let b := fun t : ℝ => if t ≤ 0 then 0 else Real.exp (-t⁻¹)
    let z := r - ∑ i, (y i) ^ 2
    explicitCutoff r y = b z / (b z + b (1 - z)) := by
  rfl

theorem explicitCutoff_smooth (r : ℝ) :
    ContDiff ℝ ∞ (explicitCutoff (M := M) r) := by
  have hic (i : Fin M) : ContDiff ℝ ∞ (fun y : LogVector M => y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (ContDiff.sum (fun i _ => (hic i).pow 2)))

theorem explicitCutoff_compact (r : ℝ) :
    HasCompactSupport (explicitCutoff (M := M) r) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : LogVector M) (Real.sqrt r)) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  by_contra! h
  exact hy (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le))

def explicitKernel (p : ℕ) (w : Weights M) (r : ℝ) (y : LogVector M) : ℂ :=
  ↑(explicitCutoff r y * score p w y)

theorem explicitKernel_eq {μ : Measure X} [IsProbabilityMeasure μ]
    {z : X → LogVector M} (hz : Measurable z) (n p : ℕ) (w : Weights M) (r : ℝ) :
    (fourierValue μ z n (explicitKernel p w r)).re =
      ∫ x, explicitCutoff r (∑ j, z (x j)) * score p w (∑ j, z (x j))
        ∂(Measure.pi (fun _ : Fin n => μ)) := by
  have hc : HasCompactSupport (explicitKernel p w r) :=
    ((explicitCutoff_compact r).mul_right (f' := score p w)).comp_left
      (g := Complex.ofReal) (by simp)
  have hd : ContDiff ℝ ∞ (explicitKernel p w r) :=
    Complex.ofRealCLM.contDiff.comp ((explicitCutoff_smooth r).mul (score_smooth p w))
  rw [fourierValue_eq hz n hc hd]
  simp only [explicitKernel, integral_complex_ofReal, Complex.ofReal_re]

theorem sup_explicitCutoff {μ : Measure X} {v : X → LogVector M} (hv : Measurable v)
    {g : X → ℝ} (hg : Integrable g μ) (h₀ : ∀ x, 0 ≤ g x) :
    (⨆ r : ℝ, ∫ x, explicitCutoff r (v x) * g x ∂μ) = ∫ x, g x ∂μ := by
  let h (r : ℝ) (x : X) := explicitCutoff r (v x) * g x
  have hm (r : ℝ) : AEStronglyMeasurable (h r) μ :=
    ((explicitCutoff_smooth r).continuous.measurable.comp hv).aestronglyMeasurable.mul hg.1
  have hpos (r : ℝ) (x : X) : 0 ≤ h r x :=
    mul_nonneg (Real.smoothTransition.nonneg _) (h₀ x)
  have hle (r : ℝ) (x : X) : h r x ≤ g x :=
    mul_le_of_le_one_left (h₀ x) (Real.smoothTransition.le_one _)
  have hu (r : ℝ) : (∫ x, h r x ∂μ) ≤ ∫ x, g x ∂μ :=
    integral_mono (hg.mono_nonneg (hm r) (.of_forall (hpos r)) (.of_forall (hle r))) hg (hle r)
  have ht : Tendsto (fun k : ℕ => ∫ x, h k x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    simp only [integral_eq_setToFun]
    refine tendsto_setToFun_of_dominated_convergence (dominatedFinMeasAdditive_weightedSMul μ)
      g (fun k => hm k) hg ?_ ?_
    · intro k
      refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (hpos k x)]
      exact hle k x
    · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (1 + ∑ i, (v x i)^2))] with k hk
      have he : explicitCutoff k (v x) = 1 :=
        Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr hk)
      simp [h, he]
  have hb : BddAbove (Set.range fun r : ℝ => ∫ x, h r x ∂μ) := by
    refine ⟨∫ x, g x ∂μ, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact hu r
  exact le_antisymm (ciSup_le hu)
    (le_of_tendsto ht (.of_forall fun k => le_ciSup hb (k : ℝ)))

end Power

namespace Experiment

variable (E : Experiment X n M) (μ : ProbabilityMeasure X)

/-- Fourier score with an elementary kernel specified for every real parameter. -/
def explicitFourierScore (w : Weights M) : ℝ :=
  ⨅ d : ℝ, ⨆ r : ℝ, (Power.fourierValue (μ : Measure X) (E.logVector μ d)
    n (Power.explicitKernel (M+2) w r)).re

def explicitFourierConverse : ℝ :=
  1 - sInf (Set.range (E.explicitFourierScore μ))

theorem explicitFourierScore_sup (w : Weights M) (d : ℝ) :
    (⨆ r : ℝ, (Power.fourierValue (μ : Measure X) (E.logVector μ d)
      n (Power.explicitKernel (M+2) w r)).re) =
    ∫ x, E.perturbedScore μ w (perturb d) x ∂(Measure.pi (fun _ : Fin n => (μ : Measure X))) := by
  simp_rw [Power.explicitKernel_eq (E.measurable_logVector μ d), E.score_sum_logVector μ w d]
  exact Power.sup_explicitCutoff
    (Finset.measurable_sum _ fun j _ => (E.measurable_logVector μ d).comp (measurable_pi_apply j))
    (E.integrable_perturbedScore μ w (perturb_pos d).le)
    (E.perturbedScore_nonneg μ w (perturb_pos d).le)

theorem explicitFourierScore_eq (w : Weights M) :
    E.explicitFourierScore μ w = E.fourierScore μ w := by
  unfold explicitFourierScore fourierScore
  simp_rw [E.explicitFourierScore_sup μ w, E.fourierScore_sup μ w]

theorem explicitFourierConverse_eq :
    E.explicitFourierConverse μ = E.fourierConverse μ := by
  rw [explicitFourierConverse, fourierConverse, funext (E.explicitFourierScore_eq μ)]

theorem explicitFourierConverse_power :
    E.explicitFourierConverse μ = E.powerConverse μ ((M : ℝ) + 2) :=
  (E.explicitFourierConverse_eq μ).trans (E.fourierConverse_eq μ)

end Experiment
end
end MinimaxTesting
