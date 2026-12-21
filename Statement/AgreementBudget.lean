import Statement
import Statement.AgreementRisk

/-! Explicit parameters for every polynomial query budget. -/

set_option autoImplicit false
open MeasureTheory
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

/-- A fixed finite mask design defeats every deterministic procedure at the
given depth. The same hidden word law witnesses both failures of its scalar output. -/
def Hard (F : Type*) [Fintype F] (M : ℕ) [NeZero M] (k : ℕ) : Prop :=
  ∃ D : Mask.Design (F → F) M (Fintype.card F), D.rate = 1 / 2 ∧
    ∀ [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
      (P : Probe (Mask.Query (F → F) M) ℝ k),
      let hn := (show 0 < 2 by decide)
      ∃ p : Mask.Law (F → F),
        let E := Mask.row D p hn
        let y := P.run (maskOracle D p hn)
        SamePairs p.val (uniform (F → F)) ∧
        (∀ i j, 1 / 2 ≤ E.letterOverlap E.meanLaw i j) ∧
        1 / (4 * (M : ℝ)) < |y - E.minimaxRisk| ∧
        1 / (4 * (M : ℝ)) < |y - E.powerConverse E.meanLaw ((M : ℝ)+2)|

/-- One bound for the alphabet size depending only on the desired degree. -/
def alphabetFloor (a : ℕ) : ℕ :=
  let t := 16*a + 1
  4*t^2 + 80 * t.factorial + 18 * (48 * t.factorial)^3 + 2

theorem polynomial_budget {a q : ℕ} (ha : 1 ≤ a) (hq : alphabetFloor a ≤ q) :
    let t := 16*a + 1
    2 ≤ t ∧ 4*t^2 ≤ q ∧ 4*q^6 ≤ q^8 ∧ 80*q^2*t.factorial < q^8 ∧
    2 * ((q^8)^a + q^4 + 1)^2 * (48 * t.factorial)^3 ≤ q^t := by
  intro t
  change 4*t^2 + 80 * t.factorial + 18 * (48 * t.factorial)^3 + 2 ≤ q at hq
  have hq2 : 2 ≤ q := by omega
  have hq0 : 0 < q := by omega
  refine ⟨by unfold t; omega, by omega, ?_, ?_, ?_⟩
  · calc
      _ ≤ q^2 * q^6 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = q^8 := by ring
  · calc
      _ = 80 * t.factorial * q^2 := by ring
      _ < q * q^2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hq0 _)
      _ = q^3 := by ring
      _ ≤ q^8 := Nat.pow_le_pow_right hq0 (by decide)
  · have h4 : q^4 ≤ (q^8)^a := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hq0 (by omega)
    have h1 : 1 ≤ (q^8)^a := Nat.one_le_pow _ _ (by positivity)
    calc
      _ ≤ 2 * (3 * (q^8)^a)^2 * (48 * t.factorial)^3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
      _ = 18 * (48 * t.factorial)^3 * q^(16*a) := by ring
      _ ≤ q * q^(16*a) := Nat.mul_le_mul_right _ (by omega)
      _ = q^t := (pow_succ' q (16*a)).symm

/-- Every sufficiently large finite field furnishes an explicit obstruction for
M equal to the eighth power of its cardinality, at arbitrary fixed degree a. -/
theorem polynomial_failure (F : Type*) [Fintype F] [Field F] {a : ℕ}
    (ha : 1 ≤ a) (hq : alphabetFloor a ≤ Fintype.card F) :
    Hard F (Fintype.card F ^ 8) ((Fintype.card F ^ 8)^a) := by
  obtain ⟨ht, hq', hM, hprec, hk⟩ := polynomial_budget ha hq
  refine ⟨halfMask hM, rfl, ?_⟩
  intro _ _ P
  exact precision_failure hM ht hq' hk hprec P

end
end MinimaxTesting.Agreement
