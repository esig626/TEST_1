import Statement
import Statement.PowerFourier
import Statement.PowerTransform

/-!
A Fourier formula with two scalar optimizations for arbitrary experimental laws.
Each occurrence of a sampling law is through the individual-observation integral.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology

namespace MinimaxTesting.Experiment

noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

def perturb (d : ℝ) := (|d| + 1)⁻¹

theorem perturb_pos (d : ℝ) : 0 < perturb d :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (abs_nonneg d) zero_lt_one)

theorem perturb_le (d : ℝ) : perturb d ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (abs_nonneg d))

variable (E : Experiment X n M) (μ : ProbabilityMeasure X)

def letterDensity (i : Fin M) (x : X) :=
  ((E.R i : Measure X).rnDeriv (μ : Measure X) x).toReal

def logVector (d : ℝ) (x : X) : Power.LogVector M :=
  WithLp.toLp 2 (fun i => Real.log (E.letterDensity μ i x + perturb d))

def fourierScore (w : Weights M) : ℝ :=
  ⨅ d : ℝ, ⨆ r : ℝ, (Power.fourierValue (μ : Measure X) (E.logVector μ d)
    n (Power.scoreKernel (M+2) w r)).re

def fourierConverse : ℝ := 1 - sInf (Set.range (E.fourierScore μ))

def perturbedScore (w : Weights M) (d : ℝ) (x : Sample X n) :=
  Power.norm ((M : ℝ) + 2)
    (fun i => w.val i * ∏ j, (E.letterDensity μ i (x j) + d))

theorem measurable_letterDensity (i : Fin M) : Measurable (E.letterDensity μ i) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem measurable_logVector (d : ℝ) : Measurable (E.logVector μ d) := by
  have h : Measurable (fun x i => Real.log (E.letterDensity μ i x + perturb d)) :=
    measurable_pi_iff.mpr fun i => ((E.measurable_letterDensity μ i).add_const _).log
  exact (WithLp.measurable_toLp 2 _).comp h

theorem measurable_perturbedScore (w : Weights M) (d : ℝ) :
    Measurable (E.perturbedScore μ w d) := by
  have hm (i : Fin M) : Measurable (fun x : Sample X n =>
      w.val i * ∏ j, (E.letterDensity μ i (x j) + d)) :=
    measurable_const.mul (Finset.measurable_prod Finset.univ
      (f := fun j (x : Sample X n) => E.letterDensity μ i (x j) + d)
      fun j _ => ((E.measurable_letterDensity μ i).comp (measurable_pi_apply j)).add_const _)
  exact (Finset.measurable_sum _ (fun i _ =>
    (hm i).pow_const ((M : ℝ) + 2))).pow_const ((M : ℝ) + 2)⁻¹

theorem perturbedScore_nonneg (w : Weights M) {d : ℝ} (hd : 0 ≤ d) (x : Sample X n) :
    0 ≤ E.perturbedScore μ w d x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (mul_nonneg (w.nonnegative i) (Finset.prod_nonneg fun _ _ =>
      add_nonneg ENNReal.toReal_nonneg hd)) _) _

theorem perturbedScore_mono (w : Weights M) {c d : ℝ} (hc : 0 ≤ c) (h : c ≤ d)
    (x : Sample X n) : E.perturbedScore μ w c x ≤ E.perturbedScore μ w d x := by
  have hp : (0 : ℝ) ≤ (M : ℝ) + 2 := by positivity
  have h₀ (i : Fin M) : 0 ≤ w.val i * ∏ j, (E.letterDensity μ i (x j) + c) :=
    mul_nonneg (w.nonnegative i) (Finset.prod_nonneg fun _ _ =>
      add_nonneg ENNReal.toReal_nonneg hc)
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (h₀ i) _)
    _ (inv_nonneg.mpr hp)
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (h₀ i)
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ => add_nonneg ENNReal.toReal_nonneg hc)
      (fun _ _ => add_le_add_right h _)) (w.nonnegative i)) hp

theorem integrable_perturbedScore (w : Weights M) {d : ℝ} (hd : 0 ≤ d) :
    Integrable (E.perturbedScore μ w d) (Measure.pi (fun _ : Fin n => (μ : Measure X))) := by
  let u (i : Fin M) (x : Sample X n) :=
    w.val i * ∏ j, (E.letterDensity μ i (x j) + d)
  have h₀ (i : Fin M) (x : Sample X n) : 0 ≤ u i x :=
    mul_nonneg (w.nonnegative i) (Finset.prod_nonneg fun _ _ =>
      add_nonneg ENNReal.toReal_nonneg hd)
  have hi (i : Fin M) : Integrable (E.letterDensity μ i) (μ : Measure X) :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
  have hsum : Integrable (fun x => ∑ i, u i x)
      (Measure.pi (fun _ : Fin n => (μ : Measure X))) := by
    refine integrable_finsetSum _ fun i _ => ?_
    exact (Integrable.fintype_prod (f := fun _ : Fin n =>
      fun x => E.letterDensity μ i x + d) (fun _ => (hi i).add (integrable_const d))).const_mul _
  refine (hsum.const_mul ((M : ℝ) ^ ((M : ℝ) + 2)⁻¹)).mono_nonneg
    (E.measurable_perturbedScore μ w d).aestronglyMeasurable
    (.of_forall (E.perturbedScore_nonneg μ w hd)) (.of_forall fun x => ?_)
  have hp : (1 : ℝ) ≤ (M : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have h := Power.interpolation E.labelsNonempty hp (fun i => h₀ i x)
  exact h.2.2.trans (mul_le_mul_of_nonneg_left (Finset.sup'_le E.labelsNonempty _ fun i hi' =>
    Finset.single_le_sum (f := fun j => u j x) (fun j _ => h₀ j x) hi')
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem score_sum_logVector (w : Weights M) (d : ℝ) (x : Sample X n) :
    Power.score (M+2) w (∑ j, E.logVector μ d (x j)) = E.perturbedScore μ w (perturb d) x := by
  unfold Power.score perturbedScore
  have hexp (i : Fin M) :
      Real.exp ((∑ j, E.logVector μ d (x j)) i) =
        ∏ j, (E.letterDensity μ i (x j) + perturb d) := by
    change Real.exp (EuclideanSpace.proj (𝕜 := ℝ) i (∑ j, E.logVector μ d (x j))) = _
    rw [map_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact Real.exp_log (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (perturb_pos d))
  simp only [hexp, Nat.cast_add, Nat.cast_ofNat]

theorem fourierScore_sup (w : Weights M) (d : ℝ) :
    (⨆ r : ℝ, (Power.fourierValue (μ : Measure X) (E.logVector μ d)
      n (Power.scoreKernel (M+2) w r)).re) =
      ∫ x, E.perturbedScore μ w (perturb d) x ∂(Measure.pi (fun _ : Fin n => (μ : Measure X))) := by
  simp_rw [Power.scoreKernel_eq (E.measurable_logVector μ d), E.score_sum_logVector μ w d]
  exact Power.sup_cutoff
    (Finset.measurable_sum _ fun j _ => (E.measurable_logVector μ d).comp (measurable_pi_apply j))
    (E.integrable_perturbedScore μ w (perturb_pos d).le)
    (E.perturbedScore_nonneg μ w (perturb_pos d).le)

theorem continuous_perturbedScore (w : Weights M) (x : Sample X n) :
    Continuous (fun d => E.perturbedScore μ w d x) := by
  have hp : (0 : ℝ) ≤ (M : ℝ) + 2 := by positivity
  have hm (i : Fin M) :
      Continuous (fun d : ℝ => (w.val i * ∏ j, (E.letterDensity μ i (x j) + d)) ^
        ((M : ℝ) + 2)) :=
    (continuous_const.mul (continuous_finsetProd _ fun _ _ =>
      continuous_const.add continuous_id)).rpow_const (fun _ => Or.inr hp)
  exact (continuous_finsetSum _ (fun i _ => hm i)).rpow_const
    (fun _ => Or.inr (inv_nonneg.mpr hp))

theorem fourierScore_eq (w : Weights M) :
    E.fourierScore μ w = E.powerIntegral μ ((M : ℝ) + 2) w := by
  let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
  let J (d : ℝ) := ∫ x, E.perturbedScore μ w d x ∂P
  have hle (d : ℝ) : J 0 ≤ J (perturb d) :=
    integral_mono (E.integrable_perturbedScore μ w le_rfl)
      (E.integrable_perturbedScore μ w (perturb_pos d).le)
      (E.perturbedScore_mono μ w le_rfl (perturb_pos d).le)
  have hb : BddBelow (Set.range (fun d => J (perturb d))) := by
    refine ⟨J 0, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact hle d
  have ht : Tendsto (fun k : ℕ => perturb k) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ))
        (g := fun k => (k : ℝ) + 1) (fun _ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, perturb, Nat.abs_cast] using h
  have hJ : Tendsto (fun k : ℕ => J (perturb k)) atTop (𝓝 (J 0)) := by
    unfold J
    simp only [integral_eq_setToFun]
    refine tendsto_setToFun_of_dominated_convergence (dominatedFinMeasAdditive_weightedSMul P)
      (E.perturbedScore μ w 1)
      (fun k => (E.measurable_perturbedScore μ w (perturb k)).aestronglyMeasurable)
      (E.integrable_perturbedScore μ w zero_le_one) ?_ ?_
    · intro k
      refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (E.perturbedScore_nonneg μ w (perturb_pos k).le x)]
      exact E.perturbedScore_mono μ w (perturb_pos k).le (perturb_le k) x
    · exact .of_forall fun x => ((E.continuous_perturbedScore μ w x).tendsto 0).comp ht
  have hz : J 0 = E.powerIntegral μ ((M : ℝ) + 2) w := by
    simp only [J, P, perturbedScore, add_zero, letterDensity, powerIntegral, productDensity]
  unfold fourierScore
  simp_rw [E.fourierScore_sup μ w]
  rw [← hz]
  exact le_antisymm (ge_of_tendsto hJ (.of_forall fun k => ciInf_le hb (k : ℝ)))
    (le_ciInf hle)

theorem fourierConverse_eq :
    E.fourierConverse μ = E.powerConverse μ ((M : ℝ) + 2) := by
  rw [fourierConverse, powerConverse, funext (E.fourierScore_eq μ)]

/-- The finite-dimensional Fourier expression passes the finite comparison tests
for every experiment, including the unrestricted mixture comparison. -/
theorem fourierConverse_bounds (hμ : ∀ c, (E.R c : Measure X) ≪ (μ : Measure X)) :
    let t := E.fourierConverse μ
    let s := 1 - E.minimaxRisk
    t ∈ Set.Icc (0 : ℝ) 1 ∧
    1 - Real.sqrt s + Real.sqrt s * E.minimaxRisk / 4 ≤ t ∧
    t ≤ E.minimaxRisk ∧
    1 - t ≤ 2 * s ∧
    1 - Real.sqrt (1 - E.mixtureConverse) ≤ t ∧
    t ≤ 1 - (1 - E.mixtureConverse)^2 := by
  rw [E.fourierConverse_eq μ, ← E.transformedConverse_eq μ]
  exact E.transformedConverse_bounds μ hμ

end
end MinimaxTesting.Experiment

