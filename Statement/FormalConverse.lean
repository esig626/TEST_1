import Statement.FormalHolder
import Statement.Imports.ExtendedRealSums

/-! The full order- and direction-optimized converse with a common mixture. -/

set_option autoImplicit false

open MeasureTheory
open scoped Classical

namespace MinimaxTesting.Experiment

noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M)

def admissible : Set ℝ :=
  {ε : ℝ | ε ∈ Set.Ioc (0 : ℝ) 1 ∧
    (⨆ w : Weights M, ∑ c : Fin M,
      ⨆ order : Set.Ioi (1 : ℝ), contribution ε (E.sampleLaw c) (E.mixture w) order) ≤ 1}

theorem admissible_of_rule (K : DecisionRule (Sample X n) M)
    {ε : ℝ} (he : ε ∈ Set.Ioc (0 : ℝ) 1) (hK : E.globalError K ≤ ε) :
    ε ∈ E.admissible := by
  refine ⟨he, iSup_le fun w => ?_⟩
  calc
    _ ≤ ∑ c, (↑(∫ x, K.weight c x ∂(E.mixture w)) : EReal) :=
      Finset.sum_le_sum fun c _ => iSup_le fun a =>
        K.contribution_le c _ _ he ((E.error_le_global K c).trans hK) a
    _ = 1 := by rw [← EReal.coe_finsetSum, K.integral_sum, EReal.coe_one]

theorem one_admissible : 1 ∈ E.admissible := by
  obtain ⟨i, _⟩ := E.labelsNonempty
  let K : DecisionRule (Sample X n) M := DecisionRule.fixed i
  exact E.admissible_of_rule K ⟨zero_lt_one, le_rfl⟩ (E.globalError_mem K).2

theorem mixtureConverse_le {ε : ℝ} (hε : ε ∈ E.admissible) : E.mixtureConverse ≤ ε :=
  csInf_le (s := E.admissible) ⟨0, fun _ h => h.1.1.le⟩ hε

theorem converse : E.minimaxRisk ≥ E.mixtureConverse := by
  apply le_csInf E.errors_nonempty
  rintro _ ⟨K, rfl⟩
  by_contra! h
  obtain ⟨ε, hg, hm⟩ := exists_between h
  have hε : ε ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨(E.globalError_mem K).1.trans_lt hg, hm.le.trans (E.mixtureConverse_le E.one_admissible)⟩
  exact hm.not_ge (E.mixtureConverse_le (E.admissible_of_rule K hε hg.le))

end

end MinimaxTesting.Experiment
