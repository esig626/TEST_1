import Statement
import Statement.SamplingBudget
import Statement.RandomResult
import Statement.GainGuarantees
import Statement.GainAverage

/-! Arithmetic identities and a quantitative guarantee under ideal independent draws.
The discrete sampling primitives and the ideal-draw bound are separate conjuncts. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting
open Prefix MinimaxTesting.Convolution
noncomputable section
universe u

theorem arithmetic :
    MW.GainGuarantees ∧ MW.AverageGuarantees ∧ Random.Guarantees ∧
    (∀ m : ℕ, (m:ℝ) ≤ 2^Prefix.width m ∧ Prefix.width m ≤ m+1) ∧
    (∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M),
      (∀ i j, i ≠ j → E.letterOverlap E.meanLaw i j = 0) →
      E.minimaxRisk = 0 ∧ good E 0 0 0) ∧
    (∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M)
      (b K : ℕ) (_hk : 0 < K) (i j : Fin M) (_hij : i ≠ j)
    (_h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (e : Pairs M → Code M (depth n M b)) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E (base n M) (e p)) (tolerance n M b) (a p)),
    let hm : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two
    let hq := granularity_pos hm
    let η := 1/(granularity M:ℝ)
    let N := steps M (granularity M) K
    let P := approx E (base_mem E.n_pos hm) e (tolerance_pos n M b) ha
    let G := MW.roundGain hm hq
    let next := fun w z => MW.step w (G w z) (MW.roundGain_nonneg hm hq w z)
      (η^2/M) (by have := (MW.resolution hq).1; positivity)
    let cost := fun w z => MW.avg w (G w z)
    0 < N ∧ 0 < P.mass ∧ (∑ p, pairWeight P e (base n M) p) = P.mass ∧
      run (drawPair P e (base n M)) next cost (fun y => ¬good E P.mass η (y/N))
        N (MW.start hm) 0 ≤ 1 / (K:ℝ)) := by
  exact ⟨MW.rationalGain, MW.averageGain, Random.guarantees, width_bounds, no_pair, budget⟩

end
end MinimaxTesting
