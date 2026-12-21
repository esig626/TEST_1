import Statement
import Statement.FormalDual
import Statement.FormalAccuracy

/-! The Rényi mixture converse for arbitrary measurable spaces. -/

set_option autoImplicit false

namespace MinimaxTesting

universe u

theorem mixtureProof : MixtureTheorem.{u} := by
  intro X _ n M E
  exact ⟨E.dual, E.converse, E.accuracy, E.sqrt_accuracy⟩

end MinimaxTesting
