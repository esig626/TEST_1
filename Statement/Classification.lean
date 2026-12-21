import Statement
import Statement.RegionFamily
import Statement.Resolution

/-! Joint export of the complete quantitative execution theorem and the
two-grid classification of all sets of rates for all real limits. -/
set_option autoImplicit false
open Filter Topology
namespace MinimaxTesting
open Realization
universe u

def Regions : Prop :=
  (∀ {γ : ℝ}, 0 < γ → ∀ e : Bool, ∀ {n M : ℕ}, 0 < n → 2 ≤ M →
    (γ ∈ cellInterval e n M ↔ size e γ n = M)) ∧
  (∀ {γ : ℝ}, 0 < γ → ∀ (e : Bool) (q : ℕ → ℕ → ℝ) (x : ℝ),
    γ ∈ region e q x ↔ onPath q (size e γ) x) ∧
  (∀ r b t : ℕ → ℕ → ℝ,
    (∀ n M, 0 < n → 2 ≤ M → FourierTests.Cell.{u} n M (r n M) (b n M) (t n M)) →
    (∀ e x, rates r e x = region e t x) ∧ Represented (rates r) ∧ Attained (rates r)) ∧
  (∀ q : Bool → ℕ → ℕ → ℝ, (∀ e n M, q e n M ∈ Set.Icc (0:ℝ) 1) →
    ∃ A : Family, ∀ e : Bool, ∀ γ : ℝ, 0 < γ →
      let m := size e γ
      (∀ᶠ n in atTop, risk A n (m n) = q e n (m n) * (1 - (m n:ℝ)⁻¹)) ∧
      ∀ x : ℝ, onPath (risk A) m x ↔ Tendsto (fun n => q e n (m n)) atTop (𝓝 x)) ∧
  (∀ D : Bool → ℝ → Set ℝ, Attained D ↔ Represented D)

theorem classification :
    Regions.{u} ∧ Components.{u} ∧ Joint.Access.{u} ∧ PathClaims.{u} ∧
      DecisionClaims.{u} ∧ Joint.JointGrid.{u} := by
  refine ⟨⟨in_cell,in_region,?_,grid_inverse,attained_iff⟩,resolution⟩
  intro r b t h
  have hp := of_cells r b t h
  exact ⟨criterion r b t h,hp,(attained_iff _).mpr hp⟩

end MinimaxTesting
