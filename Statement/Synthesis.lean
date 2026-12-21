import Statement
import Statement.PowerExplicit
import Statement.ScorePrecision

/-!
Single replay target for the explicit Fourier formula, finite sample sets,
rate tests, stability under certified approximation and path prescription.
There is no assumption about a numerical integration algorithm.
-/

open Filter Topology MeasureTheory
namespace MinimaxTesting.FourierTests
open Transfer Realization
noncomputable section
universe u

theorem synthesis :
    (∀ {M : ℕ} (r : ℝ) (y : Power.LogVector M),
      let b := fun t : ℝ => if t ≤ 0 then 0 else Real.exp (-t⁻¹)
      let z := r - ∑ i, (y i)^2
      Power.explicitCutoff r y = b z / (b z + b (1 - z))) ∧
    (∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M),
      (∃ μ : ProbabilityMeasure X, ∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) ∧
      ∀ μ : ProbabilityMeasure X, (∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) →
        let t := E.explicitFourierConverse μ
        let r := E.minimaxRisk
        let b := E.mixtureConverse
        t = E.powerConverse μ ((M : ℝ) + 2) ∧
        Cell.{u} n M r b t ∧ FiniteTests M r b t ∧
        1 - Real.sqrt (1 - r) + Real.sqrt (1 - r) * r / 4 ≤ t) ∧
    (∀ {m : ℕ → ℕ} {r b t : ℕ → ℝ},
      (∀ n, valid m n → Cell.{u} n (m n) (r n) (b n) (t n)) →
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, sampleTests m r t ε) ∧
    (∀ {r b t : ℕ → ℕ → ℝ},
      (∀ n M, 0 < n → 2 ≤ M → Cell.{u} n M (r n M) (b n M) (t n M)) →
      ∀ γ : ℝ, 0 < γ → ∀ e : Bool,
        let m := size e γ
        Tests (curve r m) (curve b m) (curve t m)) ∧
    (∀ {n M : ℕ} {r b t z δ : ℝ}, Cell.{u} n M r b t →
      |z - t| ≤ δ → 8 * (M : ℝ) * δ ≤ max 0 (z - δ) →
      Approved.{u} n M r b (max 0 (z - δ))) ∧
    (∀ {n M : ℕ} {r b y : ℝ}, Approved.{u} n M r b y →
      Accurate r y ∧ 1 - y ≤ 3 * (1 - r)) ∧
    (∀ {m : ℕ → ℕ} {r b y : ℕ → ℝ},
      (∀ᶠ n in atTop, Approved.{u} n (m n) (r n) (b n) (y n)) →
      matching y r ∧ matching (fun n => 1 - r n) (fun n => 1 - y n) ∧
      (Tendsto r atTop (𝓝 0) ↔ Tendsto y atTop (𝓝 0)) ∧
      (Tendsto r atTop (𝓝 1) ↔ Tendsto y atTop (𝓝 1))) ∧
    (∀ (b : ℕ → Bool) (γ : ℕ → ℝ), (∀ i, 0 < γ i) →
      Function.Injective (fun i => (b i,γ i)) →
      ∀ u : ℕ → ℕ → ℝ, (∀ i n, u i n ∈ Set.Icc (0 : ℝ) 1) →
      ∃ A : Family, ∀ i : ℕ,
        let m := size (b i) (γ i)
        (∀ᶠ n in atTop, risk A n (m n) = u i n * (1 - (m n : ℝ)⁻¹)) ∧
        ∀ a : ℝ, onPath (risk A) m a ↔ Tendsto (u i) atTop (𝓝 a)) := by
  refine ⟨Power.explicitCutoff_formula, ?_, fourier_tests.2.1, fourier_tests.2.2,
    fun h he hs => enclosure_stop h he hs, fun h => margin h,
    fun h => precision_limits h, prescribe⟩
  intro n M X ms E
  refine ⟨dominates E, fun μ hμ => ?_⟩
  dsimp only
  refine ⟨E.explicitFourierConverse_power μ, ⟨X,ms,E,μ,hμ,rfl,rfl,
    E.explicitFourierConverse_eq μ⟩, ?_⟩
  rw [E.explicitFourierConverse_eq μ]
  exact ⟨(fourier_tests.1 E).2 μ hμ, (E.fourierConverse_bounds μ hμ).2.1⟩

end
end MinimaxTesting.FourierTests
