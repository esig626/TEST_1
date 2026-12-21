import Statement
import Statement.WeightGridRelative
import Statement.ScorePrecision

/-! Transfer the relative grid bounds to the accuracy and exponent tests. -/

set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting.Experiment
noncomputable section
universe u

variable {X : Type u} [ms : MeasurableSpace X] {n M : ℕ} (E : Experiment X n M)
variable (μ : ProbabilityMeasure X)
variable (hμ : ∀ i, (E.R i : Measure X) ≪ (μ : Measure X))

include hμ in
/-- This supplies the row hypothesis of FourierTests.precision_limits. -/
theorem powerGrid_approved (N : ℕ) (hN : 4 * M^2 ≤ N) :
    FourierTests.Approved.{u} n M E.minimaxRisk E.mixtureConverse
      (E.powerGridConverse μ N) := by
  obtain ⟨hy,hl⟩ := E.powerGrid_loss μ hμ N hN
  exact ⟨E.powerConverse μ ((M : ℝ) + 2),
    ⟨X, ms, E, μ, hμ, rfl, rfl, (E.fourierConverse_eq μ).symm⟩, hy, hl⟩

include hμ in
/-- A finite set of priors with no risk-dependent mesh parameter. -/
theorem powerGrid_tests (N : ℕ) (hN : 4 * M^2 ≤ N) :
    let y := E.powerGridConverse μ N
    (E.powerGrid N).Nonempty ∧ (E.powerGrid N).card ≤ (N+1)^M ∧
    y ∈ Set.Icc (0 : ℝ) 1 ∧
    1 - Real.sqrt (1 - E.minimaxRisk) ≤ y ∧ y ≤ E.minimaxRisk ∧
    1 - y ≤ 3 * (1 - E.minimaxRisk) ∧
    1 - Real.sqrt (1 - E.mixtureConverse) ≤ y ∧
    y ≤ 1 - (1 - E.mixtureConverse)^2 := by
  intro y
  obtain ⟨ha, hs⟩ := FourierTests.margin (E.powerGrid_approved μ hμ N hN)
  obtain ⟨_, hB, hB', _⟩ := mixtureProof E
  have hb : Transfer.Accurate E.minimaxRisk E.mixtureConverse :=
    ⟨E.minimaxRisk_mem.1, E.minimaxRisk_mem.2, hB', hB⟩
  exact ⟨E.powerGrid_nonempty N, E.powerGrid_card N,
    ⟨(Transfer.interval ha).1, ha.2.2.2.trans ha.2.1⟩,
    ha.2.2.1, ha.2.2.2, hs, (sub_le_sub_left
      (Real.sqrt_le_sqrt (sub_le_sub_left hB _)) _).trans ha.2.2.1,
    ha.2.2.2.trans (Transfer.interval hb).2.2.1⟩

end
end MinimaxTesting.Experiment
