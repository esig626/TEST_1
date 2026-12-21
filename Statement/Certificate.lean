import Statement
import Statement.CertificateAffinity
import Statement.ScorePrecision

/-!
A positive precision scale can be certified from any overlapping pair.
At exact zero the pairwise criterion replaces an enclosure search.
-/

set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting.Experiment
open FourierTests
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M) (μ : ProbabilityMeasure X)

/-- Integral of the sum of pairwise minima, counting each unordered pair once.
This normalization is used in analysis only. -/
def totalOverlap : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, E.sampleOverlap μ i j) / 2

/-- The better of two one-observation lower bounds for this pair. -/
def pairScale (i j : Fin M) : ℝ :=
  max (E.letterOverlap μ i j ^ n / 2)
    ((1 - Real.sqrt (1 - E.letterAffinity μ i j ^ (2*n))) / 2)

/-- Successful lower-endpoint test and its finite guarantees. -/
def stopped (z δ : ℝ) : Prop :=
  let y := max 0 (z - δ)
  8 * (M : ℝ) * δ ≤ y ∧ Approved.{u} n M E.minimaxRisk E.mixtureConverse y ∧
  Transfer.Accurate E.minimaxRisk y ∧ 1 - y ≤ 3 * (1 - E.minimaxRisk)

variable (hμ : ∀ i, (E.R i : Measure X) ≪ (μ : Measure X))

include hμ in
theorem totalOverlap_bounds :
    E.minimaxRisk ≤ E.totalOverlap μ ∧
    E.totalOverlap μ ≤ (M : ℝ) * (M - 1) * E.minimaxRisk := by
  let row (i : Fin M) := ∑ j ∈ Finset.univ.erase i, E.sampleOverlap μ i j
  change E.minimaxRisk ≤ (∑ i, row i) / 2 ∧
    (∑ i, row i) / 2 ≤ (M : ℝ) * (M - 1) * E.minimaxRisk
  constructor
  · obtain ⟨i,hi⟩ := E.risk_le_sampleOverlap_sum μ hμ
    change E.minimaxRisk ≤ row i at hi
    have hr : row i ≤ ∑ j ∈ Finset.univ.erase i, row j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have h : E.sampleOverlap μ i j = E.sampleOverlap μ j i := by
        unfold sampleOverlap
        exact integral_congr_ae (.of_forall fun _ => min_comm _ _)
      rw [h]
      exact Finset.single_le_sum (f := E.sampleOverlap μ j)
        (fun k _ => E.sampleOverlap_nonneg μ j k)
        (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm,Finset.mem_univ _⟩)
    rw [← Finset.sum_erase_add _ row (Finset.mem_univ i)]
    linarith
  · have hm := E.M_ge_two
    have hr (i : Fin M) : row i ≤ ((M : ℝ) - 1) * (2 * E.minimaxRisk) := by
      calc
        _ ≤ ∑ _j ∈ Finset.univ.erase i, 2 * E.minimaxRisk :=
          Finset.sum_le_sum fun j hj => E.sampleOverlap_le_twice_risk μ hμ i j
            (Finset.ne_of_mem_erase hj).symm
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at ht
    linarith

include hμ in
theorem pairScale_le (i j : Fin M) (hij : i ≠ j) : E.pairScale μ i j ≤ E.minimaxRisk :=
  max_le (E.letterOverlap_lower μ hμ i j hij) (E.letterAffinity_lower μ hμ i j hij).2

include hμ in
theorem stop_of_pairScale (i j : Fin M) (hij : i ≠ j) {z δ : ℝ}
    (herr : |z - E.fourierConverse μ| ≤ δ)
    (hprec : (16 * (M : ℝ) + 4) * δ ≤ E.pairScale μ i j) :
    E.stopped z δ := by
  have hc : Cell.{u} n M E.minimaxRisk E.mixtureConverse (E.fourierConverse μ) :=
    ⟨X, inferInstance, E, μ, hμ, rfl, rfl, rfl⟩
  have ht := (cell_tests hc).2.1.2.2.1
  have hs : 8 * (M : ℝ) * δ ≤ max 0 (z - δ) := by
    apply le_max_of_le_right
    linarith [E.pairScale_le μ hμ i j hij, E.sqrt_accuracy, (abs_le.mp herr).1]
  have ha := enclosure_stop hc herr hs
  exact ⟨hs, ha, margin ha⟩

include hμ in
theorem stopping_cases :
    (E.minimaxRisk = 0 ∧ E.mixtureConverse = 0 ∧ E.fourierConverse μ = 0 ∧ E.stopped 0 0) ∨
    (0 < E.minimaxRisk ∧ ∃ i j, i ≠ j ∧ 0 < E.letterOverlap μ i j ∧
      ∃ k : ℕ, (16 * (M : ℝ) + 4) * (1/2 : ℝ)^k ≤ E.pairScale μ i j ∧
      ∀ z δ, |z - E.fourierConverse μ| ≤ δ → δ ≤ (1/2 : ℝ)^k → E.stopped z δ) := by
  rcases E.minimaxRisk_mem.1.eq_or_lt with hr | hr
  · left
    have hc : Cell.{u} n M E.minimaxRisk E.mixtureConverse (E.fourierConverse μ) :=
      ⟨X, inferInstance, E, μ, hμ, rfl, rfl, rfl⟩
    obtain ⟨ht,hb,_⟩ := (cell_tests hc).2
    have ht0 : E.fourierConverse μ = 0 :=
      le_antisymm (ht.2.2.2.trans_eq hr.symm) (Transfer.interval ht).1
    have hb0 : E.mixtureConverse = 0 :=
      le_antisymm (hb.2.2.2.trans_eq hr.symm) (Transfer.interval hb).1
    have hs : 8 * (M : ℝ) * 0 ≤ max 0 ((0 : ℝ) - 0) := by simp
    have ha := enclosure_stop hc (z := 0) (δ := 0) (by simp [ht0]) hs
    exact ⟨hr.symm, hb0, ht0, hs, ha, margin ha⟩
  · right
    have h : ¬ ∀ i j, i ≠ j → E.letterOverlap μ i j = 0 :=
      mt (E.risk_zero_iff_letterOverlap_zero μ hμ).mpr hr.ne'
    push Not at h
    obtain ⟨i,j,hij,hd⟩ := h
    have hd' := lt_of_le_of_ne (E.letterOverlap_nonneg μ i j) (Ne.symm hd)
    have hp : 0 < E.pairScale μ i j :=
      lt_of_lt_of_le (div_pos (pow_pos hd' n) (by norm_num : (0 : ℝ) < 2)) (le_max_left _ _)
    have hM : 0 < 16 * (M : ℝ) + 4 := by positivity
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hp hM) (by norm_num : (1/2 : ℝ) < 1)
    have hk' : (16 * (M : ℝ) + 4) * (1/2 : ℝ)^k ≤ E.pairScale μ i j := by
      rw [mul_comm]
      exact ((lt_div_iff₀ hM).mp hk).le
    refine ⟨hr, i, j, hij, hd', k, hk', fun z δ hz hδ =>
      E.stop_of_pairScale μ hμ i j hij hz ?_⟩
    exact (mul_le_mul_of_nonneg_left hδ hM.le).trans hk'

include hμ in
theorem large_letterOverlap :
    ∃ i j, i ≠ j ∧ E.minimaxRisk ≤ ((M : ℝ) - 1) * E.letterOverlap μ i j := by
  obtain ⟨i,hi⟩ := E.risk_le_letterOverlap_sum μ hμ
  have hm := E.M_ge_two
  have hne : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image _ (E.letterOverlap μ i) hne
  refine ⟨i,j,(Finset.ne_of_mem_erase hj).symm,hi.trans ?_⟩
  calc
    _ ≤ ∑ _k ∈ Finset.univ.erase i, E.letterOverlap μ i j := Finset.sum_le_sum hj'
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]

include hμ in
/-- A certified dyadic lower endpoint for a single overlap suffices.
The number of score bits is n times the overlap exponent plus a label term. -/
theorem stop_dyadic (i j : Fin M) (hij : i ≠ j) {a b : ℕ} {z δ : ℝ}
    (ha : 32 * (M : ℝ) + 8 ≤ 2^a) (hb : (1/2 : ℝ)^b ≤ E.letterOverlap μ i j)
    (herr : |z - E.fourierConverse μ| ≤ δ) (hδ : δ ≤ (1/2 : ℝ)^(a+b*n)) :
    E.stopped z δ := by
  apply E.stop_of_pairScale μ hμ i j hij herr
  apply le_trans _ (le_max_left _ _)
  have h : (32 * (M : ℝ) + 8) * δ ≤ E.letterOverlap μ i j ^ n := by
    calc
      _ ≤ (2 : ℝ)^a * (1/2 : ℝ)^(a+b*n) :=
        mul_le_mul ha hδ ((abs_nonneg _).trans herr) (by positivity)
      _ = ((1/2 : ℝ)^b)^n := by
        rw [pow_add, ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1/2) = 1 by norm_num,
          one_pow, one_mul, pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hb _
  linarith

/-- Single replay target. Only the pairwise letter integrals are needed to
choose a precision. Sample overlaps are intermediate quantities for analysis. -/
theorem overlapCertificate :
    ((∀ i, (E.R i : Measure X) ≪ (E.meanLaw : Measure X)) ∧
      (∀ᵐ x ∂(E.meanLaw : Measure X), ∀ i, E.letterDensity E.meanLaw i x ≤ (M : ℝ))) ∧
    (∀ᵐ x ∂(E.meanLaw : Measure X), ∑ i, E.letterDensity E.meanLaw i x = (M : ℝ)) ∧
    (∃ ν : ProbabilityMeasure X, (∀ i, (E.R i : Measure X) ≪ (ν : Measure X)) ∧
      (∀ᵐ x ∂(ν : Measure X), ∀ i, E.letterDensity ν i x ≤ (M : ℝ))) ∧
    ∀ μ : ProbabilityMeasure X, (∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) →
      let r := E.minimaxRisk
      let d := E.letterOverlap μ
      let A := E.letterAffinity μ
      let D := E.sampleOverlap μ
      let t := E.fourierConverse μ
      (r = 0 ↔ ∀ i j, i ≠ j → d i j = 0) ∧
      (r = 0 ↔ ∀ i j, i ≠ j → A i j = 0) ∧
      (∀ i j, i ≠ j →
        0 ≤ d i j ∧ 0 ≤ A i j ∧ (d i j)^n ≤ D i j ∧ D i j ≤ 2*r ∧
        D i j ≤ (A i j)^n ∧ (A i j)^(2*n) ≤ D i j * (2 - D i j) ∧
        (d i j)^n / 2 ≤ r ∧ (A i j)^(2*n) / 4 ≤ r ∧
        (1 - Real.sqrt (1 - (A i j)^(2*n))) / 2 ≤ r) ∧
      (∃ i, r ≤ ∑ j ∈ Finset.univ.erase i, d i j) ∧
      (∃ i, r ≤ ∑ j ∈ Finset.univ.erase i, D i j) ∧
      (∃ i, r ≤ ∑ j ∈ Finset.univ.erase i, (A i j)^n) ∧
      (∃ i j, i ≠ j ∧ r ≤ ((M : ℝ) - 1) * d i j) ∧
      (r ≤ E.totalOverlap μ ∧ E.totalOverlap μ ≤ (M : ℝ) * (M - 1) * r) ∧
      (∀ i j, i ≠ j → ∀ z δ, |z - t| ≤ δ →
        (16 * (M : ℝ) + 4) * δ ≤ E.pairScale μ i j → E.stopped z δ) ∧
      (∀ i j, i ≠ j → ∀ (a b : ℕ) (z δ : ℝ),
        32 * (M : ℝ) + 8 ≤ 2^a → (1/2 : ℝ)^b ≤ d i j →
        |z - t| ≤ δ → δ ≤ (1/2 : ℝ)^(a+b*n) → E.stopped z δ) ∧
      ((r = 0 ∧ E.mixtureConverse = 0 ∧ t = 0 ∧ E.stopped 0 0) ∨
       (0 < r ∧ ∃ i j, i ≠ j ∧ 0 < d i j ∧
        ∃ k : ℕ, (16 * (M : ℝ) + 4) * (1/2 : ℝ)^k ≤ E.pairScale μ i j ∧
          ∀ z δ, |z - t| ≤ δ → δ ≤ (1/2 : ℝ)^k → E.stopped z δ)) := by
  refine ⟨E.meanLaw_spec, E.sum_letterDensity_meanLaw, E.bounded_dominator, fun ν hν => ?_⟩
  dsimp only
  exact ⟨E.risk_zero_iff_letterOverlap_zero ν hν, E.risk_zero_iff_letterAffinity_zero ν hν,
    fun i j hij => ⟨E.letterOverlap_nonneg ν i j, E.letterAffinity_nonneg ν i j,
      E.letterOverlap_pow_le_sample ν i j, E.sampleOverlap_le_twice_risk ν hν i j hij,
      (E.sampleOverlap_affinity ν hν i j).1, (E.sampleOverlap_affinity ν hν i j).2,
      E.letterOverlap_lower ν hν i j hij, E.letterAffinity_lower ν hν i j hij⟩,
    E.risk_le_letterOverlap_sum ν hν, E.risk_le_sampleOverlap_sum ν hν,
    E.risk_le_letterAffinity_sum ν hν, E.large_letterOverlap ν hν, E.totalOverlap_bounds ν hν,
    fun i j hij _ _ => E.stop_of_pairScale ν hν i j hij,
    fun i j hij _ _ _ _ => E.stop_dyadic ν hν i j hij,
    E.stopping_cases ν hν⟩

end
end MinimaxTesting.Experiment
