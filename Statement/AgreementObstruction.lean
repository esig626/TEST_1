import Statement
import Statement.AgreementBudget
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite

/-! Unbounded label sizes and arbitrary polynomial depth for exact deterministic
probes at two observations. -/

set_option autoImplicit false
open MeasureTheory
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

/-- Arbitrarily large finite fields yield the depth obstruction at each degree.
The number of labels is the eighth power of the field size. -/
theorem unbounded_failure (a N : ℕ) (ha : 1 ≤ a) :
    ∃ (F : Type) (_ : Fintype F) (_ : Field F),
      N ≤ Fintype.card F ^ 8 ∧ Hard F (Fintype.card F ^ 8) ((Fintype.card F ^ 8)^a) := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max N (alphabetFloor a))
  let _ : Fact q.Prime := ⟨hp⟩
  have hcard := ZMod.card q
  refine ⟨ZMod q, inferInstance, inferInstance, ?_, polynomial_failure (ZMod q) ha ?_⟩
  · rw [hcard]
    exact (max_le_iff.mp hq).1.trans (Nat.le_self_pow (by decide) _)
  · rw [hcard]
    exact (max_le_iff.mp hq).2

/-- Joint replay target. In the final clause the design and alphabet are fixed
before the procedure is chosen. Its one real output misses both targets on one
input, with the pairwise overlap uniformly bounded below. -/
theorem obstruction :
    (∀ {X : Type} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M),
      |E.minimaxRisk - E.powerConverse E.meanLaw ((M : ℝ)+2)| ≤ 1 / (M : ℝ)) ∧
    (∀ {F : Type} [Fintype F] [Field F] {M t k : ℕ} [NeZero M]
      [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
      (hM : 4 * Fintype.card F ^ 6 ≤ M), 2 ≤ t → 4 * t ^ 2 ≤ Fintype.card F →
      2 * (k + Fintype.card F ^ 4 + 1)^2 * (48 * t.factorial)^3 ≤ Fintype.card F ^ t →
      let D := halfMask hM
      let hn := (show 0 < 2 by decide)
      let U := uniformWords F
      (∀ {Y : Type} (P : Probe (Mask.Query (F → F) M) Y k),
        ∃ p : Mask.Law (F → F),
          P.run (maskOracle D p hn) = P.run (maskOracle D U hn) ∧ SamePairs p.val U.val ∧
          1 / (32 * (Fintype.card F : ℝ)^2 * t.factorial) ≤
            |(Mask.row D U hn).minimaxRisk - (Mask.row D p hn).minimaxRisk|) ∧
      (80 * Fintype.card F ^ 2 * t.factorial < M →
        ∀ P : Probe (Mask.Query (F → F) M) ℝ k,
        ∃ p : Mask.Law (F → F),
          let E := Mask.row D p hn
          let y := P.run (maskOracle D p hn)
          SamePairs p.val (uniform (F → F)) ∧
          (∀ i j, 1 / 2 ≤ E.letterOverlap E.meanLaw i j) ∧
          1 / (4 * (M : ℝ)) < |y - E.minimaxRisk| ∧
          1 / (4 * (M : ℝ)) < |y - E.powerConverse E.meanLaw ((M : ℝ)+2)|)) ∧
    ∀ a N : ℕ, 1 ≤ a →
      ∃ (F : Type) (_ : Fintype F) (_ : Field F),
        let M := Fintype.card F ^ 8
        N ≤ M ∧
        ∃ D : Mask.Design (F → F) M (Fintype.card F), D.rate = 1 / 2 ∧
          ∀ [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
            (P : Probe (Mask.Query (F → F) M) ℝ (M^a)),
            let hn := (show 0 < 2 by decide)
            ∃ p : Mask.Law (F → F),
              let E := Mask.row D p hn
              let y := P.run (maskOracle D p hn)
              SamePairs p.val (uniform (F → F)) ∧
              (∀ i j, 1 / 2 ≤ E.letterOverlap E.meanLaw i j) ∧
              1 / (4 * (M : ℝ)) < |y - E.minimaxRisk| ∧
              1 / (4 * (M : ℝ)) < |y - E.powerConverse E.meanLaw ((M : ℝ)+2)| := by
  refine ⟨fun E => score_accuracy E, ?_, unbounded_failure⟩
  intro F _ _ M t k _ _ _ hM ht hq hk
  exact ⟨fun {_} => risk_trace hM ht hq hk, precision_failure hM ht hq hk⟩

end
end MinimaxTesting.Agreement
