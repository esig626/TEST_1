import Statement
import Statement.CertificateMean

/-! Single-observation overlap and the normalization for pairwise sampling. -/

set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

/-- Under a rule supported on maximizers of a nonnegative score, each
cross contribution is bounded by the smaller of the two scores. -/
private theorem max_rule_min (hne : (Finset.univ : Finset (Fin M)).Nonempty)
    (f : Fin M → X → ℝ) (hf : ∀ i, Measurable (f i)) (hf₀ : ∀ i x, 0 ≤ f i x) :
    ∃ K : DecisionRule X M, ∀ i j x, f i x * K.weight j x ≤ min (f i x) (f j x) := by
  obtain ⟨K,hK⟩ := DecisionRule.maximizer hne f hf
  refine ⟨K, fun i j x =>
    le_min (mul_le_of_le_one_right (hf₀ i x) (K.weight_le_one j x)) ?_⟩
  let m := Finset.univ.sup' hne fun c => f c x
  have hle (k : Fin M) : f k x ≤ m := Finset.le_sup' (fun c => f c x) (Finset.mem_univ k)
  have hz : (∑ k, (m - f k x) * K.weight k x) = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, K.sum_one, mul_one, hK x]
    exact sub_self _
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (sub_nonneg.mpr (hle k)) (K.nonnegative k x))).mp hz j
      (Finset.mem_univ j)
  rw [sub_mul, sub_eq_zero] at hj
  exact (mul_le_mul_of_nonneg_right (hle i) (K.nonnegative j x)).trans
    (hj.trans_le (mul_le_of_le_one_right (hf₀ j x) (K.weight_le_one j x)))

namespace Experiment
variable (E : Experiment X n M) (μ : ProbabilityMeasure X)

def letterOverlap (i j : Fin M) : ℝ :=
  ∫ x, min (E.letterDensity μ i x) (E.letterDensity μ j x) ∂(μ : Measure X)

def sampleOverlap (i j : Fin M) : ℝ :=
  ∫ x, min (E.productDensity μ i x) (E.productDensity μ j x)
    ∂(Measure.pi (fun _ : Fin n => (μ : Measure X)))

theorem letterOverlap_nonneg (i j : Fin M) : 0 ≤ E.letterOverlap μ i j :=
  integral_nonneg fun _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem sampleOverlap_nonneg (i j : Fin M) : 0 ≤ E.sampleOverlap μ i j :=
  integral_nonneg fun x => le_min (E.productDensity_nonneg μ i x) (E.productDensity_nonneg μ j x)

theorem integrable_letterDensity (i : Fin M) :
    Integrable (E.letterDensity μ i) (μ : Measure X) :=
  integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))

theorem integrable_productDensity (i : Fin M) :
    Integrable (E.productDensity μ i) (Measure.pi (fun _ : Fin n => (μ : Measure X))) :=
  Integrable.fintype_prod (f := fun _ : Fin n => E.letterDensity μ i)
    (fun _ => E.integrable_letterDensity μ i)

theorem letterOverlap_pow_le_sample (i j : Fin M) :
    E.letterOverlap μ i j ^ n ≤ E.sampleOverlap μ i j := by
  let f (x : X) := min (E.letterDensity μ i x) (E.letterDensity μ j x)
  have hf : Integrable f (μ : Measure X) :=
    (E.integrable_letterDensity μ i).inf (E.integrable_letterDensity μ j)
  have h₀ (x : X) : 0 ≤ f x := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h := integral_fintype_prod_eq_pow (ι := Fin n) (μ := (μ : Measure X)) f
  rw [Fintype.card_fin] at h
  refine h.symm.trans_le (integral_mono
    (Integrable.fintype_prod (f := fun _ : Fin n => f) (fun _ => hf))
    ((E.integrable_productDensity μ i).inf (E.integrable_productDensity μ j)) ?_)
  intro x
  exact le_min
    (Finset.prod_le_prod₀ (fun k _ => h₀ (x k)) (fun _ _ => min_le_left _ _))
    (Finset.prod_le_prod₀ (fun k _ => h₀ (x k)) (fun _ _ => min_le_right _ _))

variable (hμ : ∀ i, (E.R i : Measure X) ≪ (μ : Measure X))

include hμ in
theorem integral_letterDensity (i : Fin M) :
    (∫ x, E.letterDensity μ i x ∂(μ : Measure X)) = 1 := by
  unfold letterDensity
  rw [Measure.integral_toReal_rnDeriv (hμ i)]
  simp

include hμ in
theorem integral_productDensity (i : Fin M) :
    (∫ x, E.productDensity μ i x ∂(Measure.pi (fun _ : Fin n => (μ : Measure X)))) = 1 := by
  have h := integral_fintype_prod_eq_pow (ι := Fin n) (μ := (μ : Measure X))
    (E.letterDensity μ i)
  rw [E.integral_letterDensity μ hμ i, one_pow] at h
  exact h

include hμ in
theorem density_weight (K : DecisionRule (Sample X n) M) (i j : Fin M) :
    let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
    let g := fun x => E.productDensity μ i x * K.weight j x
    Integrable g P ∧ (∫ x, g x ∂P) = E.alpha K j i := by
  have hi := K.integrable_weight j (E.sampleLaw i)
  rw [E.sampleLaw_withDensity μ i (hμ i),
    integrable_withDensity_iff_integrable_smul' (E.measurable_productDensity μ i).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (E.productDensity_nonneg μ i _)] at hi
  refine ⟨hi, ?_⟩
  unfold alpha
  rw [E.sampleLaw_withDensity μ i (hμ i),
    integral_withDensity_eq_integral_toReal_smul
      (E.measurable_productDensity μ i).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (E.productDensity_nonneg μ i _)]

include hμ in
theorem sampleOverlap_le_twice_risk (i j : Fin M) (hij : i ≠ j) :
    E.sampleOverlap μ i j ≤ 2 * E.minimaxRisk := by
  suffices E.sampleOverlap μ i j / 2 ≤ E.minimaxRisk by linarith
  apply le_csInf E.errors_nonempty
  rintro _ ⟨K, rfl⟩
  obtain ⟨hi,hi'⟩ := E.density_weight μ hμ K i i
  obtain ⟨hj,hj'⟩ := E.density_weight μ hμ K j i
  have ha : E.alpha K i j ≤ E.globalError K := by
    refine (Finset.single_le_sum (f := fun k => E.alpha K k j)
      (fun k _ => (E.alpha_mem K k j).1) (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩)).trans ?_
    rw [E.error_eq_sub]
    exact E.error_le_global K j
  have hp := E.integrable_productDensity μ i
  have hv : E.sampleOverlap μ i j ≤ 1 - E.alpha K i i + E.alpha K i j := by
    rw [← E.integral_productDensity μ hμ i, ← hi', ← hj', ← integral_sub' hp hi,
      ← integral_add (hp.sub hi) hj]
    apply integral_mono (hp.inf (E.integrable_productDensity μ j)) ((hp.sub hi).add hj)
    intro x
    let a := E.productDensity μ i x
    let b := E.productDensity μ j x
    let t := K.weight i x
    change min a b ≤ a - a*t + b*t
    have ht : 0 ≤ t := K.nonnegative i x
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr (K.weight_le_one i x)
    linarith [mul_le_mul_of_nonneg_right (min_le_left a b) ht',
      mul_le_mul_of_nonneg_right (min_le_right a b) ht]
  linarith [E.error_le_global K i]

private theorem risk_le_pair_sum (K : DecisionRule (Sample X n) M)
    (D : Fin M → Fin M → ℝ) (h : ∀ i j, E.alpha K j i ≤ D i j) :
    ∃ i, E.minimaxRisk ≤ ∑ j ∈ Finset.univ.erase i, D i j := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' E.labelsNonempty
    (fun i => ∑ j ∈ Finset.univ.erase i, E.alpha K j i)
  exact ⟨i, (E.minimaxRisk_le_global K).trans
    (hi.trans_le (Finset.sum_le_sum fun j _ => h i j))⟩

include hμ in
theorem risk_le_sampleOverlap_sum :
    ∃ i, E.minimaxRisk ≤ ∑ j ∈ Finset.univ.erase i, E.sampleOverlap μ i j := by
  obtain ⟨K,hK⟩ := max_rule_min E.labelsNonempty (E.productDensity μ)
    (E.measurable_productDensity μ) (E.productDensity_nonneg μ)
  refine E.risk_le_pair_sum K _ fun i j => ?_
  obtain ⟨hi,he⟩ := E.density_weight μ hμ K i j
  exact he.symm.trans_le (integral_mono hi
    ((E.integrable_productDensity μ i).inf (E.integrable_productDensity μ j)) (hK i j))

include hμ in
theorem risk_le_letterOverlap_sum :
    ∃ i, E.minimaxRisk ≤ ∑ j ∈ Finset.univ.erase i, E.letterOverlap μ i j := by
  obtain ⟨K,hK⟩ := max_rule_min E.labelsNonempty (E.letterDensity μ)
    (E.measurable_letterDensity μ) (fun _ _ => ENNReal.toReal_nonneg)
  let l : Fin n := ⟨0, E.n_pos⟩
  let L : DecisionRule (Sample X n) M :=
    ⟨fun j x => K.weight j (x l), fun j => (K.measurable_weight j).comp (measurable_pi_apply l),
      fun j x => K.nonnegative j (x l), fun x => K.sum_one (x l)⟩
  refine E.risk_le_pair_sum L _ fun i j => ?_
  have he : MeasurePreserving (fun x : Sample X n => x l) (E.sampleLaw i) (E.R i : Measure X) :=
    measurePreserving_eval (fun _ : Fin n => (E.R i : Measure X)) l
  have hi := (integrable_toReal_rnDeriv_mul_iff (hμ i)).mpr
    (K.integrable_weight j (E.R i : Measure X))
  calc
    E.alpha L j i = ∫ x, K.weight j x ∂(E.R i : Measure X) := by
      have h := integral_map (μ := E.sampleLaw i) he.measurable.aemeasurable
        (K.measurable_weight j).aestronglyMeasurable
      rw [he.map_eq] at h
      exact h.symm
    _ = ∫ x, E.letterDensity μ i x * K.weight j x ∂(μ : Measure X) :=
      (integral_toReal_rnDeriv_mul (hμ i)).symm
    _ ≤ _ := integral_mono hi
      ((E.integrable_letterDensity μ i).inf (E.integrable_letterDensity μ j)) (hK i j)

include hμ in
theorem letterOverlap_lower (i j : Fin M) (hij : i ≠ j) :
    E.letterOverlap μ i j ^ n / 2 ≤ E.minimaxRisk := by
  linarith [E.letterOverlap_pow_le_sample μ i j, E.sampleOverlap_le_twice_risk μ hμ i j hij]

include hμ in
theorem risk_zero_iff_letterOverlap_zero :
    E.minimaxRisk = 0 ↔ ∀ i j, i ≠ j → E.letterOverlap μ i j = 0 := by
  constructor
  · intro hr i j hij
    have h := E.letterOverlap_lower μ hμ i j hij
    have hz : E.letterOverlap μ i j ^ n = 0 :=
      le_antisymm (by linarith) (pow_nonneg (E.letterOverlap_nonneg μ i j) _)
    exact eq_zero_of_pow_eq_zero hz
  · intro h
    obtain ⟨i,hi⟩ := E.risk_le_letterOverlap_sum μ hμ
    rw [Finset.sum_eq_zero (fun j hj => h i j (Finset.ne_of_mem_erase hj).symm)] at hi
    exact le_antisymm hi E.minimaxRisk_mem.1

end Experiment
end
end MinimaxTesting
