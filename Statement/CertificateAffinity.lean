import Statement
import Statement.CertificateOverlap

/-! Hellinger affinity as an alternative one-observation certificate. -/

set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting.Experiment
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

private theorem affinity_quad {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s t : ℝ) :
    2 * s * t * Real.sqrt (a*b) ≤ s^2 * min a b + t^2 * (a + b - min a b) := by
  rw [Real.sqrt_mul ha]
  rcases le_total a b with hl | hl
  · rw [min_eq_left hl, add_sub_cancel_left]
    have h := sq_nonneg (s * Real.sqrt a - t * Real.sqrt b)
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at h
    linarith
  · rw [min_eq_right hl, add_sub_cancel_right]
    have h := sq_nonneg (s * Real.sqrt b - t * Real.sqrt a)
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at h
    linarith

private theorem affinity_overlap {P : Measure X} (f g : X → ℝ)
    (hf : Integrable f P) (hg : Integrable g P)
    (hmf : Measurable f) (hmg : Measurable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hfi : (∫ x, f x ∂P) = 1) (hgi : (∫ x, g x ∂P) = 1) :
    let D := ∫ x, min (f x) (g x) ∂P
    let A := ∫ x, Real.sqrt (f x * g x) ∂P
    D ≤ A ∧ A^2 ≤ D * (2 - D) := by
  intro D A
  have hd : Integrable (fun x => min (f x) (g x)) P := hf.inf hg
  have hs : Integrable (fun x => f x + g x) P := hf.add hg
  have ha : Integrable (fun x => Real.sqrt (f x * g x)) P := by
    refine hs.mono_nonneg (hmf.mul hmg).sqrt.aestronglyMeasurable
      (.of_forall fun _ => Real.sqrt_nonneg _) (.of_forall fun x => ?_)
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (hf₀ x) (hg₀ x),
      by nlinarith [mul_nonneg (hf₀ x) (hg₀ x),sq_nonneg (f x),sq_nonneg (g x)]⟩
  refine ⟨integral_mono hd ha (fun x => Real.le_sqrt_of_sq_le ?_), ?_⟩
  · rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hf₀ x) (hg₀ x)) (hf₀ x)
  have hD : D ≤ 1 := (integral_mono hd hf (fun _ => min_le_left _ _)).trans_eq hfi
  let s := 2 - D
  have hs₀ : 0 < s := by unfold s; linarith
  have hx : (∫ x, 2*s*A*Real.sqrt (f x*g x) ∂P) ≤
      ∫ x, s^2*min (f x) (g x) + A^2*(f x+g x-min (f x) (g x)) ∂P := by
    exact integral_mono (ha.const_mul _) ((hd.const_mul _).add ((hs.sub hd).const_mul _))
      (fun x => affinity_quad (hf₀ x) (hg₀ x) s A)
  have ht : Integrable (fun x => f x + g x - min (f x) (g x)) P := hs.sub hd
  rw [integral_add (hd.const_mul _) (ht.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sub hs hd, integral_add hf hg, hfi, hgi] at hx
  change 2*s*A*A ≤ s^2*D + A^2*(1+1-D) at hx
  apply le_of_mul_le_mul_left _ hs₀
  unfold s at *
  linarith

variable (E : Experiment X n M) (μ : ProbabilityMeasure X)

def letterAffinity (i j : Fin M) : ℝ :=
  ∫ x, Real.sqrt (E.letterDensity μ i x * E.letterDensity μ j x) ∂(μ : Measure X)

theorem letterAffinity_nonneg (i j : Fin M) : 0 ≤ E.letterAffinity μ i j :=
  integral_nonneg fun _ => Real.sqrt_nonneg _

theorem letterAffinity_pow (i j : Fin M) :
    E.letterAffinity μ i j ^ n =
    ∫ x, Real.sqrt (E.productDensity μ i x * E.productDensity μ j x)
      ∂(Measure.pi (fun _ : Fin n => (μ : Measure X))) := by
  let f (x : X) := Real.sqrt (E.letterDensity μ i x * E.letterDensity μ j x)
  have h := integral_fintype_prod_eq_pow (ι := Fin n) (μ := (μ : Measure X)) f
  rw [Fintype.card_fin] at h
  refine h.symm.trans (integral_congr_ae (.of_forall fun x => ?_))
  simp only [productDensity]
  rw [← Finset.prod_mul_distrib, Real.sqrt_prod _
    (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  rfl

variable (hμ : ∀ i, (E.R i : Measure X) ≪ (μ : Measure X))

include hμ in
theorem sampleOverlap_affinity (i j : Fin M) :
    E.sampleOverlap μ i j ≤ E.letterAffinity μ i j ^ n ∧
    E.letterAffinity μ i j ^ (2*n) ≤ E.sampleOverlap μ i j * (2 - E.sampleOverlap μ i j) := by
  rw [Nat.mul_comm 2 n, pow_mul, E.letterAffinity_pow]
  exact affinity_overlap (E.productDensity μ i) (E.productDensity μ j)
    (E.integrable_productDensity μ i) (E.integrable_productDensity μ j)
    (E.measurable_productDensity μ i) (E.measurable_productDensity μ j)
    (E.productDensity_nonneg μ i) (E.productDensity_nonneg μ j)
    (E.integral_productDensity μ hμ i) (E.integral_productDensity μ hμ j)

include hμ in
theorem letterAffinity_lower (i j : Fin M) (hij : i ≠ j) :
    E.letterAffinity μ i j ^ (2*n) / 4 ≤ E.minimaxRisk ∧
    (1 - Real.sqrt (1 - E.letterAffinity μ i j ^ (2*n))) / 2 ≤ E.minimaxRisk := by
  have h := (E.sampleOverlap_affinity μ hμ i j).2
  have hl := E.sampleOverlap_le_twice_risk μ hμ i j hij
  have hs : 1 - E.sampleOverlap μ i j ≤ Real.sqrt (1 - E.letterAffinity μ i j ^ (2*n)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  constructor <;> linarith [sq_nonneg (E.sampleOverlap μ i j)]

include hμ in
theorem risk_le_letterAffinity_sum :
    ∃ i, E.minimaxRisk ≤ ∑ j ∈ Finset.univ.erase i, E.letterAffinity μ i j ^ n := by
  obtain ⟨i,hi⟩ := E.risk_le_sampleOverlap_sum μ hμ
  exact ⟨i,hi.trans (Finset.sum_le_sum fun j _ => (E.sampleOverlap_affinity μ hμ i j).1)⟩

include hμ in
theorem risk_zero_iff_letterAffinity_zero :
    E.minimaxRisk = 0 ↔ ∀ i j, i ≠ j → E.letterAffinity μ i j = 0 := by
  constructor
  · intro hr i j hij
    have h := (E.letterAffinity_lower μ hμ i j hij).1
    have hz : E.letterAffinity μ i j ^ (2*n) = 0 :=
      le_antisymm (by linarith) (pow_nonneg (E.letterAffinity_nonneg μ i j) _)
    exact eq_zero_of_pow_eq_zero hz
  · intro h
    obtain ⟨i,hi⟩ := E.risk_le_letterAffinity_sum μ hμ
    have hz (j : Fin M) (hj : j ∈ Finset.univ.erase i) : E.letterAffinity μ i j ^ n = 0 := by
      rw [h i j (Finset.ne_of_mem_erase hj).symm, zero_pow E.n_pos.ne']
    rw [Finset.sum_eq_zero hz] at hi
    exact le_antisymm hi E.minimaxRisk_mem.1

end
end MinimaxTesting.Experiment
