import Statement
import Statement.ProposalPrecision
import Statement.FiniteOptimizer

/-! Joint replay for the overlap proposal and the inexact finite optimizer. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting
open FourierTests MW
noncomputable section
universe u

theorem proposalOptimizer :
    (∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M)
      (μ : ProbabilityMeasure X),
    (∀ (w : Weights M) (z : Fin M → ℝ), (∀ i, 0 ≤ z i) →
      Power.normalized w z ∈ Set.Icc (0 : ℝ) 1 ∧
      Power.pairMass z * Power.normalized w z = Power.deficit w z) ∧
    ((∫ x, Power.pairMass (E.likelihoodVector μ x)
      ∂(Measure.pi (fun _ : Fin n => (μ : Measure X)))) = E.totalOverlap μ) ∧
    ((∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) →
      (E.minimaxRisk ≤ E.totalOverlap μ ∧
        E.totalOverlap μ ≤ (M : ℝ) * (M - 1) * E.minimaxRisk) ∧
      (∀ w : Weights M,
        (∫ x, Power.pairMass (E.likelihoodVector μ x) * Power.normalized w (E.likelihoodVector μ x)
          ∂(Measure.pi (fun _ : Fin n => (μ : Measure X)))) =
          1 - E.powerIntegral μ ((M : ℝ) + 2) w) ∧
      ∀ z A ε : ℝ, 0 ≤ ε → 20 * (M : ℝ)^3 * ε ≤ 1 →
        E.totalOverlap μ ≤ 2 * A → A ≤ 2 * E.totalOverlap μ →
        |z - E.fourierConverse μ| ≤ ε * E.totalOverlap μ →
        let y := max 0 (z - 2 * ε * A)
        Approved.{u} n M E.minimaxRisk E.mixtureConverse y ∧
          Transfer.Accurate E.minimaxRisk y ∧ 1 - y ≤ 3 * (1 - E.minimaxRisk))) ∧
    (∀ {M D : ℕ} (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (π : Weights D) (z : Fin D → Fin M → ℝ) (_hz : ∀ j i, 0 ≤ z j i)
    (w : Weights M),
    let F := objective π z
    let g := direction hM hη π z w
    (∀ i, g i ∈ Set.Icc (0 : ℝ) (M/η)) ∧
      avg w g = F (smooth hM hη w) ∧ (∀ v, F (smooth hM hη v) ≤ avg v g) ∧
      F w ≤ F (smooth hM hη w) + η ∧ F w ≤ 1) ∧
    (∀ {M D : ℕ} (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (π : Weights D) (z : Fin D → Fin M → ℝ) (_hz : ∀ j i, 0 ≤ z j i)
    (G : Weights M → Fin M → ℝ) (hg : ∀ w i, 0 ≤ G w i)
    (hb : ∀ w i, G w i ≤ M/η)
    (ha : ∀ w i, |G w i - direction hM hη π z w i| ≤ η)
    (N : ℕ) (hN : 0 < N) (hsteps : Real.log M ≤ (η^2 / M) * η * N),
    let w := run hM (η^2/M) (by have := hη.1; positivity) G hg
    let y := estimate w (fun t => G (w t)) N
    let F := objective π z
    sSup (Set.range F) - 4 * η ≤ y ∧ y ≤ sSup (Set.range F) + η) := by
  exact ⟨fun _ _ => Experiment.proposal _ _, direction_props, optimize⟩

end
end MinimaxTesting
