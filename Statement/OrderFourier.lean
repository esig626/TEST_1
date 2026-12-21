import Statement
import Statement.PowerExplicit

/-! A free integral order for the elementary Fourier kernel. The law,
number of hypotheses and dimension are fixed as the order varies.
The perturbation argument follows PowerFourierTransform at arbitrary order. -/

set_option autoImplicit false
open MeasureTheory Filter Topology

namespace MinimaxTesting.Experiment
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}
variable (E : Experiment X n M) (μ : ProbabilityMeasure X) (k : ℕ)

def orderScore (w : Weights M) : ℝ :=
  ⨅ d : ℝ, ⨆ r : ℝ, (Power.fourierValue (μ : Measure X) (E.logVector μ d)
    n (Power.explicitKernel (k+2) w r)).re

def orderConverse : ℝ := 1 - sInf (Set.range (E.orderScore μ k))

def orderPerturb (w : Weights M) (d : ℝ) (x : Sample X n) :=
  Power.norm ((k : ℝ) + 2)
    (fun i => w.val i * ∏ j, (E.letterDensity μ i (x j) + d))

theorem measurable_orderPerturb (w : Weights M) (d : ℝ) :
    Measurable (E.orderPerturb μ k w d) := by
  have hm (i : Fin M) : Measurable (fun x : Sample X n =>
      w.val i * ∏ j, (E.letterDensity μ i (x j) + d)) :=
    measurable_const.mul (Finset.measurable_prod Finset.univ
      (f := fun j (x : Sample X n) => E.letterDensity μ i (x j) + d)
      fun j _ => ((E.measurable_letterDensity μ i).comp (measurable_pi_apply j)).add_const _)
  exact (Finset.measurable_sum _ (fun i _ =>
    (hm i).pow_const ((k : ℝ) + 2))).pow_const ((k : ℝ) + 2)⁻¹

theorem orderPerturb_nonneg (w : Weights M) {d : ℝ} (hd : 0 ≤ d) (x : Sample X n) :
    0 ≤ E.orderPerturb μ k w d x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (mul_nonneg (w.nonnegative i) (Finset.prod_nonneg fun _ _ =>
      add_nonneg ENNReal.toReal_nonneg hd)) _) _

theorem orderPerturb_mono (w : Weights M) {c d : ℝ} (hc : 0 ≤ c) (h : c ≤ d)
    (x : Sample X n) : E.orderPerturb μ k w c x ≤ E.orderPerturb μ k w d x := by
  have hp : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  have h₀ (i : Fin M) : 0 ≤ w.val i * ∏ j, (E.letterDensity μ i (x j) + c) :=
    mul_nonneg (w.nonnegative i) (Finset.prod_nonneg fun _ _ =>
      add_nonneg ENNReal.toReal_nonneg hc)
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (h₀ i) _)
    _ (inv_nonneg.mpr hp)
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (h₀ i)
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ => add_nonneg ENNReal.toReal_nonneg hc)
      (fun _ _ => add_le_add_right h _)) (w.nonnegative i)) hp

theorem integrable_orderPerturb (w : Weights M) {d : ℝ} (hd : 0 ≤ d) :
    Integrable (E.orderPerturb μ k w d) (Measure.pi (fun _ : Fin n => (μ : Measure X))) := by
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
  refine (hsum.const_mul ((M : ℝ) ^ ((k : ℝ) + 2)⁻¹)).mono_nonneg
    (E.measurable_orderPerturb μ k w d).aestronglyMeasurable
    (.of_forall (E.orderPerturb_nonneg μ k w hd)) (.of_forall fun x => ?_)
  have hp : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := Power.interpolation E.labelsNonempty hp (fun i => h₀ i x)
  exact h.2.2.trans (mul_le_mul_of_nonneg_left (Finset.sup'_le E.labelsNonempty _ fun i hi' =>
    Finset.single_le_sum (f := fun j => u j x) (fun j _ => h₀ j x) hi')
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem order_sum_logVector (w : Weights M) (d : ℝ) (x : Sample X n) :
    Power.score (k+2) w (∑ j, E.logVector μ d (x j)) = E.orderPerturb μ k w (perturb d) x := by
  unfold Power.score orderPerturb
  have hexp (i : Fin M) :
      Real.exp ((∑ j, E.logVector μ d (x j)) i) =
        ∏ j, (E.letterDensity μ i (x j) + perturb d) := by
    change Real.exp (EuclideanSpace.proj (𝕜 := ℝ) i (∑ j, E.logVector μ d (x j))) = _
    rw [map_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact Real.exp_log (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (perturb_pos d))
  simp only [hexp, Nat.cast_add, Nat.cast_ofNat]

theorem orderScore_sup (w : Weights M) (d : ℝ) :
    (⨆ r : ℝ, (Power.fourierValue (μ : Measure X) (E.logVector μ d)
      n (Power.explicitKernel (k+2) w r)).re) =
      ∫ x, E.orderPerturb μ k w (perturb d) x ∂(Measure.pi (fun _ : Fin n => (μ : Measure X))) := by
  simp_rw [Power.explicitKernel_eq (E.measurable_logVector μ d), E.order_sum_logVector μ k w d]
  exact Power.sup_explicitCutoff
    (Finset.measurable_sum _ fun j _ => (E.measurable_logVector μ d).comp (measurable_pi_apply j))
    (E.integrable_orderPerturb μ k w (perturb_pos d).le)
    (E.orderPerturb_nonneg μ k w (perturb_pos d).le)

theorem continuous_orderPerturb (w : Weights M) (x : Sample X n) :
    Continuous (fun d => E.orderPerturb μ k w d x) := by
  have hp : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  have hm (i : Fin M) :
      Continuous (fun d : ℝ => (w.val i * ∏ j, (E.letterDensity μ i (x j) + d)) ^
        ((k : ℝ) + 2)) :=
    (continuous_const.mul (continuous_finsetProd _ fun _ _ =>
      continuous_const.add continuous_id)).rpow_const (fun _ => Or.inr hp)
  exact (continuous_finsetSum _ (fun i _ => hm i)).rpow_const
    (fun _ => Or.inr (inv_nonneg.mpr hp))

theorem orderScore_eq (w : Weights M) :
    E.orderScore μ k w = E.powerIntegral μ ((k : ℝ) + 2) w := by
  let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
  let J (d : ℝ) := ∫ x, E.orderPerturb μ k w d x ∂P
  have hle (d : ℝ) : J 0 ≤ J (perturb d) :=
    integral_mono (E.integrable_orderPerturb μ k w le_rfl)
      (E.integrable_orderPerturb μ k w (perturb_pos d).le)
      (E.orderPerturb_mono μ k w le_rfl (perturb_pos d).le)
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
      (E.orderPerturb μ k w 1)
      (fun t => (E.measurable_orderPerturb μ k w (perturb t)).aestronglyMeasurable)
      (E.integrable_orderPerturb μ k w zero_le_one) ?_ ?_
    · intro t
      refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (E.orderPerturb_nonneg μ k w (perturb_pos t).le x)]
      exact E.orderPerturb_mono μ k w (perturb_pos t).le (perturb_le t) x
    · exact .of_forall fun x => ((E.continuous_orderPerturb μ k w x).tendsto 0).comp ht
  have hz : J 0 = E.powerIntegral μ ((k : ℝ) + 2) w := by
    simp only [J, P, orderPerturb, add_zero, letterDensity, powerIntegral, productDensity]
  unfold orderScore
  simp_rw [E.orderScore_sup μ k w]
  rw [← hz]
  exact le_antisymm (ge_of_tendsto hJ (.of_forall fun k => ciInf_le hb (k : ℝ)))
    (le_ciInf hle)

theorem orderConverse_eq :
    E.orderConverse μ k = E.powerConverse μ ((k : ℝ) + 2) := by
  rw [orderConverse, powerConverse, funext (E.orderScore_eq μ k)]

end
end MinimaxTesting.Experiment
