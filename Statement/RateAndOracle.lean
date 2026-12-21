import Statement
import Statement.ExactObstruction
import Statement.Boundary

/-! Joint replay of two independent results. The threshold examples permit
arbitrary input laws. The query obstruction assumes a specific form of access. -/
set_option autoImplicit false
open Filter Topology

namespace MinimaxTesting
open Reliability Realization
theorem rateAndOracle :
  (
    (∀ {ι : Type*} [Finite ι] (cut : Bool → ι → ℝ), (∀ e i, 0 < cut e i) →
      ∀ u : Bool → (ι → Ordering) → ℕ → ℝ, (∀ e s n, u e s n ∈ Set.Icc (0 : ℝ) 1) →
      ∃ A : Family, ∀ (e : Bool) (γ : ℝ), 0 < γ →
        Follows A (size e γ) (u e fun i => side γ (cut e i))) ∧
    (∀ a b p : Bool → ℝ, (∀ e, 0 < a e) → (∀ e, a e ≤ b e) →
      (∀ e, p e ∈ Set.Icc (0 : ℝ) 1) →
      ∀ u v : Bool → ℕ → ℝ, (∀ e n, u e n ∈ Set.Icc (0 : ℝ) 1) →
      (∀ e n, v e n ∈ Set.Icc (0 : ℝ) 1) → (∀ e, a e = b e → u e = v e) →
      ∃ A : Family, ∀ (e : Bool) (γ : ℝ), 0 < γ →
        let m := size e γ
        let w := if γ < a e then (fun _ : ℕ => (0 : ℝ)) else if γ = a e then u e
          else if γ < b e then (fun _ => p e) else if γ = b e then v e else (fun _ => 1)
        Follows A m w ∧ ∀ r : ℝ, onPath (risk A) m r ↔
          (γ < a e ∧ 0 = r) ∨ (γ = a e ∧ Tendsto (u e) atTop (𝓝 r)) ∨
          (a e < γ ∧ γ < b e ∧ p e = r) ∨ (γ = b e ∧ Tendsto (v e) atTop (𝓝 r)) ∨
          (b e < γ ∧ 1 = r))) ∧
  (
    (∀ {d k : ℕ} {c : ℝ}, 0 < c → 2 * ((k : ℝ) + 2) < c * (d : ℝ) →
      ∃ (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)) (w : Weights d),
        ∀ P : Plan d k, ∃ v : Weights d,
          P.run (value (binary r hr v)) = P.run (value (binary r hr w)) ∧
          (binary r hr w).minimaxRisk < c * (binary r hr v).minimaxRisk) ∧
    (∀ {d k : ℕ}, 4 * (k + 2) < d →
      ∃ (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)),
        ∀ P : Plan d k, ∃ w, ¬ passes (binary r hr w) (P.run (value (binary r hr w)))) ∧
    (∀ {d : ℕ} (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)) (w : Weights d),
      (recoverPlan d).run (value (binary r hr w)) = (binary r hr w).minimaxRisk)) ∧
  (∀ k : ℕ, ∀ c : ℝ, 0 < c →
    ∃ (d : ℕ) (r : Fin d → ℝ) (w : Weights d),
      (∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
      ∀ q : Fin k → Fin d → ℝ, ∃ v : Weights d,
        (∀ j, (∑ i, v.val i * q j i) = ∑ i, w.val i * q j i) ∧
        cost r w < c * cost r v) :=
  ⟨Realization.boundary, Reliability.obstruction, fun k _ h => Reliability.separation k h⟩

end MinimaxTesting
