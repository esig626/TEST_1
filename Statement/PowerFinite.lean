import Statement
import Statement.PowerScalar
import Statement.FormalDual

/-!
Finite comparisons for the power norm evaluated on the weighted densities.
The one-observation transform for this quantity is a separate verification target.
-/

set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting.Experiment

noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}
variable (E : Experiment X n M) (μ : ProbabilityMeasure X)

/-- Integrated power norm at the given weights. -/
def powerIntegral (p : ℝ) (w : Weights M) : ℝ :=
  ∫ x, Power.norm p (fun i => w.val i * E.productDensity μ i x)
    ∂(Measure.pi (fun _ : Fin n => (μ : Measure X)))

/-- The converse arising from the optimized power norm. -/
def powerConverse (p : ℝ) : ℝ :=
  1 - sInf (Set.range (E.powerIntegral μ p))

variable (hμ : ∀ c, (E.R c : Measure X) ≪ (μ : Measure X))

include hμ in
theorem powerIntegral_bounds {p : ℝ} (hp : 1 ≤ p) (w : Weights M) :
    E.weightedIntegral μ w ≤ E.powerIntegral μ p w ∧
    E.powerIntegral μ p w ≤ E.weightedIntegral μ w ^ (1 - p⁻¹) ∧
    E.powerIntegral μ p w ≤ (M : ℝ) ^ p⁻¹ * E.weightedIntegral μ w := by
  let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
  let f (i : Fin M) (x : Sample X n) := w.val i * E.productDensity μ i x
  have hi (i : Fin M) : Integrable (f i) P := by
    have hc : Integrable (fun _ => (1 : ℝ)) (E.sampleLaw i) := integrable_const _
    rw [E.sampleLaw_withDensity μ i (hμ i),
      integrable_withDensity_iff_integrable_smul' (E.measurable_productDensity μ i).ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hc
    simpa only [f, P, smul_eq_mul, ENNReal.toReal_ofReal (E.productDensity_nonneg μ i _),
      mul_one] using hc.const_mul (w.val i)
  have hmass : (∫ x, ∑ i, f i x ∂P) = 1 := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine Eq.trans ?_ w.sum_one
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (∫ _x, (1 : ℝ) ∂(E.sampleLaw i)) = 1 := by simp
    rw [E.sampleLaw_withDensity μ i (hμ i),
      integral_withDensity_eq_integral_toReal_smul
        (E.measurable_productDensity μ i).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      at hc
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (E.productDensity_nonneg μ i _),
      mul_one] at hc
    unfold f P
    rw [integral_const_mul, hc, mul_one]
  exact Power.integral_interpolation E.labelsNonempty hp
    (fun i x => mul_nonneg (w.nonnegative i) (E.productDensity_nonneg μ i x))
    (fun i => measurable_const.mul (E.measurable_productDensity μ i)) hi hmass

include hμ in
theorem powerConverse_bounds {p : ℝ} (hp : 1 ≤ p) :
    E.powerConverse μ p ≤ E.minimaxRisk ∧
    1 - E.powerConverse μ p ≤ (1 - E.minimaxRisk) ^ (1 - p⁻¹) ∧
    1 - E.powerConverse μ p ≤ (M : ℝ) ^ p⁻¹ * (1 - E.minimaxRisk) := by
  obtain ⟨w, hw, hdual⟩ := E.dual μ hμ
  have hbound : ∀ v, E.weightedIntegral μ w ≤ E.powerIntegral μ p v :=
    fun v => (hw v).trans (E.powerIntegral_bounds μ hμ hp v).1
  have hlower : E.weightedIntegral μ w ≤ sInf (Set.range (E.powerIntegral μ p)) := by
    apply le_csInf ⟨_, Set.mem_range_self w⟩
    rintro _ ⟨v, rfl⟩
    exact hbound v
  have hupper : sInf (Set.range (E.powerIntegral μ p)) ≤ E.powerIntegral μ p w := by
    apply csInf_le _ (Set.mem_range_self w)
    refine ⟨E.weightedIntegral μ w, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hbound v
  obtain ⟨_, h₁, h₂⟩ := E.powerIntegral_bounds μ hμ hp w
  rw [powerConverse, hdual, sub_sub_cancel, sub_sub_cancel]
  exact ⟨sub_le_sub_left hlower _, hupper.trans h₁, hupper.trans h₂⟩

include hμ in
/-- The optimized power norm of order M+2 preserves the finite guarantee and
bounds the success probability by twice its true value. -/
theorem powerConverse_finite :
    let t := E.powerConverse μ ((M : ℝ) + 2)
    t ∈ Set.Icc (0 : ℝ) 1 ∧
    1 - Real.sqrt (1 - E.minimaxRisk) +
      Real.sqrt (1 - E.minimaxRisk) * E.minimaxRisk / 4 ≤ t ∧
    t ≤ E.minimaxRisk ∧
    1 - t ≤ 2 * (1 - E.minimaxRisk) := by
  intro t
  have hM : (2 : ℝ) ≤ M := by exact_mod_cast E.M_ge_two
  have hp : (4 : ℝ) ≤ (M : ℝ) + 2 := by linarith
  obtain ⟨h₀, h₁, h₂⟩ := E.powerConverse_bounds μ hμ
    (show (1 : ℝ) ≤ (M : ℝ) + 2 by linarith)
  obtain ⟨hr, hr'⟩ := E.minimaxRisk_mem
  have hs := sub_nonneg.mpr hr'
  have hmargin := Power.success_margin hs (sub_le_self _ hr) hp
  rw [sub_sub_cancel] at hmargin
  have hacc := E.sqrt_accuracy
  change t ≤ E.minimaxRisk at h₀
  change 1 - t ≤ _ at h₁
  have hl : 1 - Real.sqrt (1 - E.minimaxRisk) +
      Real.sqrt (1 - E.minimaxRisk) * E.minimaxRisk / 4 ≤ t := by linarith
  have hn := mul_nonneg (Real.sqrt_nonneg (1 - E.minimaxRisk)) hr
  exact ⟨⟨by linarith, h₀.trans hr'⟩, hl, h₀,
    h₂.trans (mul_le_mul_of_nonneg_right (Power.dimension_factor M) hs)⟩

end
end MinimaxTesting.Experiment
