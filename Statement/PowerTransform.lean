import Statement
import Statement.PowerFinite
import Statement.PowerMoments
import Statement.Formal

/-! An exact transform by two limits of mixed single-observation moments. -/

set_option autoImplicit false
open MeasureTheory Filter Topology

namespace MinimaxTesting

noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {n M p : ℕ}

theorem Power.norm_scale (hp : 0 < p) {a : ℝ} (ha : 0 ≤ a) {v : Fin M → ℝ}
    (hv : ∀ i, 0 ≤ v i) :
    a * Power.norm (p : ℝ) v = Power.norm (p : ℝ) (fun i => a * v i) := by
  simp only [Power.norm, Real.rpow_natCast, mul_pow, ← Finset.mul_sum]
  rw [Real.mul_rpow (pow_nonneg ha p) (Finset.sum_nonneg
    (fun i _ => pow_nonneg (hv i) p)), Real.pow_rpow_inv_natCast ha hp.ne']

namespace Experiment

variable (E : Experiment X n M) (μ : ProbabilityMeasure X)

def cappedRatio (b : ℕ) (i : Fin M) (x : X) : ℝ :=
  min (((E.R i : Measure X).rnDeriv (μ : Measure X) x).toReal) ((b : ℝ) + 1) / (b + 1 : ℝ)

/-- Uses only the individual law integrals in Power.letterMoment. -/
def transformedPower (p : ℕ) (w : Weights M) : ℝ :=
  limUnder atTop fun b : ℕ => ((b : ℝ) + 1) ^ n *
    Power.letterRoot (μ : Measure X) (E.cappedRatio μ b) w n p

def transformedConverse : ℝ :=
  1 - sInf (Set.range (E.transformedPower μ (M+2)))

theorem transformedPower_eq (hp : 0 < p) (w : Weights M) :
    E.transformedPower μ p w = E.powerIntegral μ p w := by
  let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
  let r (i : Fin M) (x : X) := ((E.R i : Measure X).rnDeriv (μ : Measure X) x).toReal
  let c (b : ℕ) (i : Fin M) (x : X) := min (r i x) ((b : ℝ) + 1)
  let u (b : ℕ) (x : Sample X n) (i : Fin M) := w.val i * ∏ j, c b i (x j)
  let q (x : Sample X n) := ∑ i, w.val i * E.productDensity μ i x
  have hb (b : ℕ) : 0 < (b : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hc (b : ℕ) (i : Fin M) (x : X) : 0 ≤ c b i x :=
    le_min ENNReal.toReal_nonneg (hb b).le
  have hcm (b : ℕ) (i : Fin M) : Measurable (c b i) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const
  have hu (b : ℕ) (x : Sample X n) (i : Fin M) : 0 ≤ u b x i :=
    mul_nonneg (w.nonnegative i) (Finset.prod_nonneg fun j _ => hc b i (x j))
  have hratio (b : ℕ) (i : Fin M) (x : X) :
      E.cappedRatio μ b i x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hc b i x) (hb b).le, (div_le_one (hb b)).mpr (min_le_right _ _)⟩
  have hscale (b : ℕ) :
      ((b : ℝ) + 1) ^ n * Power.letterRoot (μ : Measure X) (E.cappedRatio μ b) w n p =
        ∫ x, Power.norm (p : ℝ) (u b x) ∂P := by
    have hm (i : Fin M) : Measurable (E.cappedRatio μ b i) :=
      (hcm b i).div_const _
    rw [Power.letterRoot_eq hm (hratio b) w n hp, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [Power.norm_scale (v := fun i => w.val i * ∏ j, E.cappedRatio μ b i (x j)) hp (pow_nonneg (hb b).le n) (fun i =>
      mul_nonneg (w.nonnegative i) (Finset.prod_nonneg fun j _ => (hratio b i (x j)).1))]
    congr 1
    funext i
    change ((b : ℝ) + 1) ^ n * (w.val i * ∏ j, (c b i (x j) / ((b : ℝ) + 1))) =
      w.val i * ∏ j, c b i (x j)
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ (hb b).ne')]
  have hi (i : Fin M) : Integrable (r i) (μ : Measure X) :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
  have hq : Integrable q P :=
    integrable_finsetSum _ fun i _ =>
      (Integrable.fintype_prod (f := fun _ : Fin n => r i) (fun _ => hi i)).const_mul _
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hbound (b : ℕ) (x : Sample X n) (i : Fin M) : u b x i ≤ q x := by
    calc
      _ ≤ w.val i * E.productDensity μ i x := mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun j _ => hc b i (x j)) (fun j _ => min_le_left _ _))
        (w.nonnegative i)
      _ ≤ q x := Finset.single_le_sum (f := fun j => w.val j * E.productDensity μ j x)
        (fun j _ => mul_nonneg (w.nonnegative j) (E.productDensity_nonneg μ j x))
        (Finset.mem_univ i)
  unfold transformedPower powerIntegral
  simp_rw [hscale]
  apply Tendsto.limUnder_eq
  simp only [integral_eq_setToFun]
  refine tendsto_setToFun_of_dominated_convergence (dominatedFinMeasAdditive_weightedSMul P)
    (fun x => (M : ℝ) ^ (p : ℝ)⁻¹ * q x) ?_ (hq.const_mul _) ?_ ?_
  · intro b
    have hmeas (i : Fin M) : Measurable (fun x => u b x i) :=
      measurable_const.mul (Finset.measurable_prod Finset.univ
        (f := fun (j : Fin n) (x : Sample X n) => c b i (x j)) fun j _ =>
        (hcm b i).comp (measurable_pi_apply j))
    exact ((Finset.measurable_sum _ fun i _ =>
      (hmeas i).pow_const (p : ℝ)).pow_const (p : ℝ)⁻¹).aestronglyMeasurable
  · intro b
    refine .of_forall fun x => ?_
    have h := Power.interpolation E.labelsNonempty hp' (hu b x)
    obtain ⟨i, hi'⟩ := E.labelsNonempty
    have hpos := ((hu b x i).trans (Finset.le_sup' (u b x) hi')).trans h.1
    rw [Real.norm_of_nonneg hpos]
    exact h.2.2.trans (mul_le_mul_of_nonneg_left
      (Finset.sup'_le E.labelsNonempty _ (fun j _ => hbound b x j))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · refine .of_forall fun x => ?_
    have hall : ∀ᶠ b : ℕ in atTop, ∀ i j, r i (x j) ≤ (b : ℝ) + 1 := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r i (x j)))).mono
        fun b h => h.trans (le_add_of_nonneg_right zero_le_one)
    refine tendsto_const_nhds.congr' (hall.mono fun b hb' => ?_)
    change Power.norm (p : ℝ) (fun i => w.val i * E.productDensity μ i x) =
      Power.norm (p : ℝ) (u b x)
    congr 1
    funext i
    exact congrArg (w.val i * ·) (Finset.prod_congr rfl fun j _ => (min_eq_left (hb' i j)).symm)

theorem transformedConverse_eq :
    E.transformedConverse μ = E.powerConverse μ ((M : ℝ) + 2) := by
  have h : E.transformedPower μ (M+2) = E.powerIntegral μ ((M : ℝ) + 2) := by
    funext w
    simpa using E.transformedPower_eq μ (show 0 < M + 2 by omega) w
  rw [transformedConverse, powerConverse, h]

/-- Finite guarantees with a direct comparison to the unrestricted mixture expression. -/
theorem transformedConverse_bounds (hμ : ∀ c, (E.R c : Measure X) ≪ (μ : Measure X)) :
    let t := E.transformedConverse μ
    let s := 1 - E.minimaxRisk
    t ∈ Set.Icc (0 : ℝ) 1 ∧
    1 - Real.sqrt s + Real.sqrt s * E.minimaxRisk / 4 ≤ t ∧
    t ≤ E.minimaxRisk ∧
    1 - t ≤ 2 * s ∧
    1 - Real.sqrt (1 - E.mixtureConverse) ≤ t ∧
    t ≤ 1 - (1 - E.mixtureConverse)^2 := by
  rw [E.transformedConverse_eq μ]
  obtain ⟨ht, hm, hu, hs⟩ := E.powerConverse_finite μ hμ
  refine ⟨ht, hm, hu, hs, ?_, ?_⟩
  · have h := Real.sqrt_le_sqrt (sub_le_sub_left E.converse 1)
    have hn := mul_nonneg (Real.sqrt_nonneg (1 - E.minimaxRisk)) E.minimaxRisk_mem.1
    linarith
  · have h₁ : 0 ≤ 1 - E.mixtureConverse :=
      sub_nonneg.mpr (E.converse.trans E.minimaxRisk_mem.2)
    have h₂ : 1 - E.mixtureConverse ≤ Real.sqrt (1 - E.minimaxRisk) := by
      linarith [E.accuracy]
    have h := pow_le_pow_left₀ h₁ h₂ 2
    rw [Real.sq_sqrt (sub_nonneg.mpr E.minimaxRisk_mem.2)] at h
    linarith

end Experiment
end
end MinimaxTesting

