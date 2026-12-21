import Statement
import Statement.ProposalOptimizer
import Statement.OnlineOptimizer
import Statement.GridBudget

/-! Joint target for normalization, two finite optimizers and common quantization.
The hypotheses on samples and oracle accuracy are stated separately. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting
open FourierTests MW
noncomputable section
universe u

theorem streaming :
    ((∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M)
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
    sSup (Set.range F) - 4 * η ≤ y ∧ y ≤ sSup (Set.range F) + η)) ∧
    (∀ {M D : ℕ} (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (π : Weights D) (z : Fin D → Fin M → ℝ) (_hz : ∀ j i, 0 ≤ z j i)
    (G : Weights M → Fin D → Fin M → ℝ) (hg : ∀ w j i, 0 ≤ G w j i)
    (hb : ∀ w j i, G w j i ≤ M/η)
    (ha : ∀ w j i, |G w j i - pull η (Power.gain (smooth hM hη w) (z j)) i| ≤ η)
    (N : ℕ) (hN : 0 < N) (hsteps : Real.log M ≤ (η^2 / M) * η * N),
    let p := sSup (Set.range (objective π z))
    let next := fun w j => step w (G w j) (hg w j) (η^2/M) (by have := hη.1; positivity)
    let cost := fun w j => avg w (G w j)
    failure π next cost (N*(p - 6*η)) (N*(p + 2*η)) N (start hM) 0 ≤
      2 / (N * η^2)) ∧
    (∀ {J : ℕ}, 0 < J → ∀ n b : ℕ, Power.ratio J ∈ Set.Icc (0 : ℝ) 1 ∧
      1 - (n:ℝ)/J ≤ Power.ratio J ^ n ∧ Power.ratio J ^ (J*b) ≤ (1/2 : ℝ)^b) ∧
    (∀ {β : ℝ}, β ∈ Set.Icc (0 : ℝ) 1 → ∀ d t x,
      Power.grid β d t x = 0 ∨ ∃ k : ℕ, k ≤ d ∧ Power.grid β d t x = t * β^k) ∧
    (∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) (w : Weights M),
    let μ := E.meanLaw
    let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
    let A := E.totalOverlap μ
    let Y := ∫ x, Power.pairMass (E.rounded β d x) ∂P
    let F := 1 - E.powerIntegral μ ((M:ℝ)+2) w
    let Z := ∫ x, Power.deficit w (E.rounded β d x) ∂P
    let δ := β^d * (M : ℝ)^n
    (Y ≤ A ∧ β^n * A ≤ Y + (M:ℝ)^2 * δ) ∧ (Z ≤ F ∧ β^n * F ≤ Z + δ)) := by
  exact ⟨proposalOptimizer, online, Power.grid_budget, fun {_} _ => Power.grid_finite _, Experiment.rounded_integrals⟩

end
end MinimaxTesting
