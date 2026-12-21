import Statement.FormalMinimax
import Statement.Imports.ProductIntegrals

/-! The frozen product density and the attained dual formula. -/

set_option autoImplicit false

open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting

noncomputable section

universe u
variable {Ω X : Type u} [MeasurableSpace Ω] [MeasurableSpace X] {n M : ℕ}

/-- Split ties equally, including on null sets. -/
theorem DecisionRule.maximizer (hne : (Finset.univ : Finset (Fin M)).Nonempty)
    (f : Fin M → Ω → ℝ) (hf : ∀ c, Measurable (f c)) :
    ∃ K : DecisionRule Ω M, ∀ x, (∑ c, f c x * K.weight c x) =
      Finset.univ.sup' hne (fun c => f c x) := by
  let m (x : Ω) := Finset.univ.sup' hne (fun c => f c x)
  have hm : Measurable m := by
    simpa only [m, ← Finset.sup'_apply] using
      (Finset.measurable_sup' hne (f := f) (fun c _ => hf c))
  let b (c : Fin M) (x : Ω) : ℝ := if f c x = m x then 1 else 0
  have hb (c : Fin M) : Measurable (b c) :=
    Measurable.ite (measurableSet_eq_fun (hf c) hm) measurable_const measurable_const
  have hb0 (c : Fin M) (x : Ω) : 0 ≤ b c x := by unfold b; split <;> simp
  let t (x : Ω) := ∑ c, b c x
  have ht (x : Ω) : 0 < t x := by
    obtain ⟨c, hc, h⟩ := Finset.exists_mem_eq_sup' hne (fun c => f c x)
    have he : f c x = m x := h.symm
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun d => b d x) (fun i _ => hb0 i x) hc)
    simp [b, he]
  have hsum (x : Ω) : (∑ c, b c x / t x) = 1 := by
    rw [← Finset.sum_div]
    exact div_self (ht x).ne'
  refine ⟨⟨fun c x => b c x / t x,
    fun c => (hb c).div (Finset.measurable_sum _ (fun i _ => hb i)),
    fun c x => div_nonneg (hb0 c x) (ht x).le, hsum⟩, fun x => ?_⟩
  change (∑ c, f c x * (b c x / t x)) = m x
  calc
    _ = ∑ c, m x * (b c x / t x) := Finset.sum_congr rfl fun c _ => by
      by_cases h : f c x = m x
      · rw [h]
      · simp [b, h]
    _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]

namespace Experiment

variable (E : Experiment X n M) (μ : ProbabilityMeasure X)

theorem productDensity_nonneg (c : Fin M) (x : Sample X n) : 0 ≤ E.productDensity μ c x :=
  Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)

theorem measurable_productDensity (c : Fin M) : Measurable (E.productDensity μ c) := by
  unfold productDensity
  exact Finset.measurable_prod _ fun i _ =>
    ((Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i)).ennreal_toReal

theorem sampleLaw_withDensity (c : Fin M) (h : (E.R c : Measure X) ≪ (μ : Measure X)) :
    E.sampleLaw c = (Measure.pi (fun _ : Fin n => (μ : Measure X))).withDensity
      (fun x => ENNReal.ofReal (E.productDensity μ c x)) := by
  unfold sampleLaw
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  let d : Fin n → X → ℝ := fun _ y => ((E.R c : Measure X).rnDeriv (μ : Measure X) y).toReal
  have hd (i : Fin n) : Integrable (d i) ((μ : Measure X).restrict (s i)) :=
    Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)
  have hi : Integrable (E.productDensity μ c)
      (Measure.pi (fun i => (μ : Measure X).restrict (s i))) :=
    Integrable.fintype_prod (f := d) hd
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (E.productDensity_nonneg μ c))]
  unfold productDensity
  rw [integral_fin_nat_prod_eq_prod (E := fun _ : Fin n => X) d]
  simp only [d, Measure.setIntegral_toReal_rnDeriv h]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => measureReal_nonneg)]
  exact Finset.prod_congr rfl fun _ _ => ofReal_measureReal

variable (hμ : ∀ c, (E.R c : Measure X) ≪ (μ : Measure X))

include hμ in
theorem weightedSuccess_integrand (w : Weights M) (K : DecisionRule (Sample X n) M) :
    let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
    let g := fun x => ∑ c, w.val c * E.productDensity μ c x * K.weight c x
    Integrable g P ∧ (∫ x, g x ∂P) = E.weightedSuccess w K := by
  let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
  let f (c : Fin M) (x : Sample X n) := w.val c * E.productDensity μ c x * K.weight c x
  have hi (c : Fin M) : Integrable (f c) P := by
    have hk := K.integrable_weight c (E.sampleLaw c)
    rw [E.sampleLaw_withDensity μ c (hμ c),
      integrable_withDensity_iff_integrable_smul' (E.measurable_productDensity μ c).ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hk
    simpa only [f, smul_eq_mul, ENNReal.toReal_ofReal (E.productDensity_nonneg μ c _),
      mul_assoc] using hk.const_mul (w.val c)
  refine ⟨integrable_finsetSum _ (f := f) fun c _ => hi c, ?_⟩
  change (∫ x, ∑ c, f c x ∂P) = E.weightedSuccess w K
  rw [integral_finsetSum _ (fun c _ => hi c)]
  apply Finset.sum_congr rfl
  intro c _
  unfold alpha
  rw [E.sampleLaw_withDensity μ c (hμ c),
    integral_withDensity_eq_integral_toReal_smul
      (E.measurable_productDensity μ c).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [f, smul_eq_mul, ENNReal.toReal_ofReal (E.productDensity_nonneg μ c _),
    mul_assoc, integral_const_mul, P]

include hμ in
theorem weightedIntegral_optimum (w : Weights M) :
    (∃ K, E.weightedIntegral μ w = E.weightedSuccess w K) ∧
    ∀ K, E.weightedSuccess w K ≤ E.weightedIntegral μ w := by
  let f (c : Fin M) (x : Sample X n) := w.val c * E.productDensity μ c x
  obtain ⟨L, hL⟩ := DecisionRule.maximizer E.labelsNonempty f
    (fun c => measurable_const.mul (E.measurable_productDensity μ c))
  have hv : E.weightedIntegral μ w = E.weightedSuccess w L := by
    unfold weightedIntegral
    rw [← (E.weightedSuccess_integrand μ hμ w L).2]
    exact integral_congr_ae (.of_forall fun x => (hL x).symm)
  refine ⟨⟨L, hv⟩, fun K => ?_⟩
  obtain ⟨hiK, heK⟩ := E.weightedSuccess_integrand μ hμ w K
  obtain ⟨hiL, heL⟩ := E.weightedSuccess_integrand μ hμ w L
  rw [hv, ← heK, ← heL]
  apply integral_mono hiK hiL
  intro x
  change (∑ c, f c x * K.weight c x) ≤ ∑ c, f c x * L.weight c x
  rw [hL]
  let t := Finset.univ.sup' E.labelsNonempty fun i => f i x
  calc
    _ ≤ ∑ c, t * K.weight c x := Finset.sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_right (Finset.le_sup' (fun i => f i x) hc) (K.nonnegative c x)
    _ = _ := by rw [← Finset.mul_sum, K.sum_one, mul_one]

include hμ in
theorem dual :
    ∃ w : Weights M, (∀ v : Weights M, E.weightedIntegral μ w ≤ E.weightedIntegral μ v) ∧
      E.minimaxRisk = 1 - E.weightedIntegral μ w := by
  obtain ⟨w, hw⟩ := E.least_favourable
  obtain ⟨K, he⟩ := (E.weightedIntegral_optimum μ hμ w).1
  have h₁ : E.weightedIntegral μ w ≤ 1 - E.minimaxRisk := he.trans_le (hw K)
  have h₂ (v : Weights M) : 1 - E.weightedIntegral μ v ≤ E.minimaxRisk := by
    apply le_csInf E.errors_nonempty
    rintro _ ⟨L, rfl⟩
    have ht := (E.weightedSuccess_le_of_global v L).trans
      ((E.weightedIntegral_optimum μ hμ v).2 L)
    linarith
  exact ⟨w, fun v => by linarith [h₂ v], by linarith [h₂ w]⟩

end Experiment

end

end MinimaxTesting
