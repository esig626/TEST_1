import Statement
import Statement.OverlapProposal

/-! Quantitative accuracy of estimates with errors measured in total pair mass.
The hypotheses here are deterministic. No sampling or concentration hypothesis
is used to assert an event of high probability. -/
set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting.Experiment
open FourierTests
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}
variable (E : Experiment X n M) (μ : ProbabilityMeasure X)

theorem proposal_approved (hμ : ∀ i, (E.R i : Measure X) ≪ (μ : Measure X))
    {z A ε : ℝ} (hε : 0 ≤ ε) (ht : 20 * (M : ℝ)^3 * ε ≤ 1)
    (hA : E.totalOverlap μ ≤ 2 * A) (ha : A ≤ 2 * E.totalOverlap μ)
    (he : |z - E.fourierConverse μ| ≤ ε * E.totalOverlap μ) :
    Approved.{u} n M E.minimaxRisk E.mixtureConverse (max 0 (z - 2 * ε * A)) := by
  let t := E.fourierConverse μ
  have hc : Cell.{u} n M E.minimaxRisk E.mixtureConverse t :=
    ⟨X, inferInstance, E, μ, hμ, rfl, rfl, rfl⟩
  have h0 : 0 ≤ t := (Transfer.interval (cell_tests hc).2.1).1
  have hm := E.M_ge_two
  have hp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hr := E.minimaxRisk_mem.1
  have hu : E.totalOverlap μ ≤ (M : ℝ)^2 * E.minimaxRisk :=
    (E.totalOverlap_bounds μ hμ).2.trans
      (mul_le_mul_of_nonneg_right (by nlinarith : (M : ℝ) * (M - 1) ≤ (M : ℝ)^2) hr)
  have hs := abs_le.mp he
  change -_ ≤ z - t ∧ z - t ≤ _ at hs
  refine ⟨t,hc,max_le h0 ?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hA hε]
  have hl : t - max 0 (z - 2 * ε * A) ≤ 5 * ε * E.totalOverlap μ := by
    linarith [mul_le_mul_of_nonneg_left ha hε,le_max_right 0 (z - 2 * ε * A)]
  refine hl.trans ((mul_le_mul_of_nonneg_left hu (show 0 ≤ 5 * ε by positivity)).trans ?_)
  rw [le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right ht hr using 1 <;> ring

/-- The pair proposal and a sufficient deterministic tolerance for its estimates. -/
theorem proposal :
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
          Transfer.Accurate E.minimaxRisk y ∧ 1 - y ≤ 3 * (1 - E.minimaxRisk)) := by
  refine ⟨fun w z hz => Power.normalize w hz E.labelsNonempty, E.proposal_mass μ, ?_⟩
  intro hμ
  refine ⟨E.totalOverlap_bounds μ hμ, E.proposal_score μ hμ, ?_⟩
  intro z A ε hε ht hA ha he
  have h := E.proposal_approved μ hμ hε ht hA ha he
  exact ⟨h, margin h⟩

end
end MinimaxTesting.Experiment
