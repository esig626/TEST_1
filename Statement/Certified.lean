import Statement
import Statement.FiniteEvaluation

/-! Joint replay target for the overlap certificates, both grid comparisons
and finite scalar integral error propagation. -/
set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting.Experiment
noncomputable section
universe u

theorem certified :
    (∀ M d : ℕ, Fintype.card (Power.MomentSlots M d) =
      ∑ j ∈ Finset.range (d+1), M ^ j) ∧
    (∀ n M : ℕ, ∀ τ : ℝ, 0 < τ → ∃ N k : ℕ, ∃ η ρ : ℝ, M < N ∧ 0 < η ∧ 0 < ρ ∧
      ((M + 2 : ℕ) : ℝ) ≤ k * η ^ (M+2) ∧ fullRadius n M N k η ρ ≤ τ) ∧
    (∀ {M p : ℕ} {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (f : Fin M → X → ℝ), (∀ i, Measurable (f i)) →
      (∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) → ∀ j (c : Fin j → Fin M),
        Power.slot μ f p j c ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M),
    (((∀ i, (E.R i : Measure X) ≪ (E.meanLaw : Measure X)) ∧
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
          ∀ z δ, |z - t| ≤ δ → δ ≤ (1/2 : ℝ)^k → E.stopped z δ))) ∧
    (∀ μ : ProbabilityMeasure X, (∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) →
      ∀ N : ℕ, M < N →
      let t := E.powerConverse μ ((M : ℝ) + 2)
      let y := E.powerGridConverse μ N
      y ≤ t ∧ (N : ℝ) / ((N : ℝ) + M) * t ≤ y ∧
      1 - y ≤ (N : ℝ) / ((N : ℝ) - M) * (1 - t)) ∧
    (∀ μ : ProbabilityMeasure X, (∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) →
      ∀ N : ℕ, 4 * M^2 ≤ N →
      let y := E.powerGridConverse μ N
      FourierTests.Approved.{u} n M E.minimaxRisk E.mixtureConverse y ∧
      (E.powerGrid N).Nonempty ∧ (E.powerGrid N).card ≤ (N+1)^M ∧
      y ∈ Set.Icc (0 : ℝ) 1 ∧ 1 - Real.sqrt (1 - E.minimaxRisk) ≤ y ∧
      y ≤ E.minimaxRisk ∧ 1 - y ≤ 3 * (1 - E.minimaxRisk) ∧
      1 - Real.sqrt (1 - E.mixtureConverse) ≤ y ∧
      y ≤ 1 - (1 - E.mixtureConverse)^2) ∧
    ∀ N k : ℕ, ∀ η ρ : ℝ, M < N → 0 ≤ ρ → 0 ≤ η →
      ((M + 2 : ℕ) : ℝ) ≤ k * η ^ (M+2) →
      ∀ v : estimates M k, E.supplied k v ρ →
      |E.finiteValue N k v - E.fourierConverse E.meanLaw| ≤ fullRadius n M N k η ρ ∧
      ∀ i j, i ≠ j → ∀ a b : ℕ, 32 * (M : ℝ) + 8 ≤ 2^a →
        (1/2 : ℝ)^b ≤ E.letterOverlap E.meanLaw i j →
        fullRadius n M N k η ρ ≤ (1/2 : ℝ)^(a+b*n) →
        E.stopped (E.finiteValue N k v) (fullRadius n M N k η ρ) := by
  refine ⟨Power.momentSlots_card, fun n M _ h => finite_budget n M h, ?_, ?_⟩
  · intro M p X ms μ hμ f hm hu
    exact Power.slot_unit μ hm hu p
  intro n M X ms E
  refine ⟨E.overlapCertificate, fun μ hμ => E.powerGrid_relative μ hμ,
    fun μ hμ N hN => ⟨E.powerGrid_approved μ hμ N hN, E.powerGrid_tests μ hμ N hN⟩, ?_⟩
  intro N k η ρ hN hρ hη hk v hv
  exact ⟨E.finite_error hN hρ hη hk hv, fun i j hij _ _ ha hb hδ =>
    E.finite_stop i j hij ha hb hN hρ hη hk hδ v hv⟩

end
end MinimaxTesting.Experiment
