import Statement
import Statement.AllCellsCoupling

/-!
A common uniform variable realizes the full array of finite laws. If the
per-cell laws control failure and certify the successful outcomes, the
resulting array inherits the simultaneous confidence and almost sure tests.
-/

set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.AllCells
open FourierTests
noncomputable section
universe u

/-- The maps are chosen from the weights alone, before specifying bad sets,
risks, mixture bounds or output values. A cell can encode any finite number
of possible outcomes. Its size and weights may vary with both indices. -/
def Coupling : Prop :=
  IsProbabilityMeasure uniform ∧
  ∀ (N : ℕ → ℕ → ℕ) (w : ∀ n M, Weights (N n M)),
    ∃ g : ∀ n M, ℝ → Fin (N n M),
      (∀ n M, Measurable (g n M) ∧ ∀ D : Finset (Fin (N n M)),
        uniform.real {x | g n M x ∈ D} = ∑ i ∈ D, (w n M).val i) ∧
      ∀ (L : ℕ) (r b : ℕ → ℕ → ℝ) (bad : ∀ n M, Finset (Fin (N n M)))
        (y : ∀ n M, Fin (N n M) → ℝ), 0 < L →
        (∀ n M, 0 < n → 2 ≤ M →
          ValidLaw.{u} L n M (r n M) (b n M) (w n M) (bad n M) (y n M)) →
        let out := fun (x : ℝ) n M => y n M (g n M x)
        (∀ n M, Measurable fun x => out x n M) ∧
        (∃ G : Set ℝ, MeasurableSet G ∧ 1 - 1 / (2 * (L : ℝ)) ≤ uniform.real G ∧
          ∀ x ∈ G,
            (∀ n M, 0 < n → 2 ≤ M → g n M x ∉ bad n M ∧
              Bounds M (r n M) (b n M) (out x n M)) ∧
            (∀ (m : ℕ → ℕ) (ε : ℝ), Samples m (curve r m) (curve (out x) m) ε) ∧
            BothGrids r b (out x)) ∧
        (∀ᵐ x ∂uniform, BothGrids r b (out x))

theorem coupling : Coupling.{u} := by
  refine ⟨uniform_probability,?_⟩
  intro N w
  choose g hg using fun n M => realize (w n M)
  refine ⟨g,hg,?_⟩
  intro L r b bad y hL hv out
  let F := fun n M => {x | g n M x ∈ bad n M}
  have hp (n M : ℕ) (hn : 0 < n) (hM : 2 ≤ M) :
      uniform.real (F n M) ≤ 2 / (budget L n M : ℝ) :=
    ((hg n M).2 (bad n M)).trans_le (hv n M hn hM).1
  refine ⟨fun n M => (measurable_of_finite (y n M)).comp (hg n M).1,?_⟩
  exact (guarantees.{u,0} hL hp).2.2.2.2 r b out
    (fun n M hn hM x hx => (hv n M hn hM).2 (g n M x) hx)

end
end MinimaxTesting.AllCells
