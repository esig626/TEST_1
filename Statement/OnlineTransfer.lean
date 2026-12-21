import Statement
import Statement.OnlineOptimizer
import Statement.ProposalPrecision

/-! Transfer a uniform proposal error to the actual optimized Fourier score. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting
noncomputable section
universe u

theorem optimized_difference {ι : Type*} (w : ι) (F G : ι → ℝ) (hF : ∀ v, F v ≤ 1)
    {A ε : ℝ} (hA : 0 < A) (ha : ∀ v, |A * F v - (1 - G v)| ≤ ε) :
    |A * sSup (Set.range F) - (1 - sInf (Set.range G))| ≤ ε := by
  have hf : BddAbove (Set.range F) := ⟨1, by rintro _ ⟨v,rfl⟩; exact hF v⟩
  have hg : BddBelow (Set.range G) := by
    refine ⟨1 - A - ε, ?_⟩
    rintro _ ⟨v,rfl⟩
    linarith [(abs_le.mp (ha v)).1, mul_le_mul_of_nonneg_left (hF v) hA.le]
  apply abs_le.mpr
  constructor
  · have hl : 1 - A * sSup (Set.range F) - ε ≤ sInf (Set.range G) := by
      apply le_csInf ⟨_,Set.mem_range_self w⟩
      rintro _ ⟨v,rfl⟩
      linarith [(abs_le.mp (ha v)).1,
        mul_le_mul_of_nonneg_left (le_csSup hf (Set.mem_range_self v)) hA.le]
    linarith
  · have hu : A * sSup (Set.range F) ≤ 1 - sInf (Set.range G) + ε := by
      rw [mul_comm, ← le_div_iff₀ hA]
      apply csSup_le ⟨_,Set.mem_range_self w⟩
      rintro _ ⟨v,rfl⟩
      rw [le_div_iff₀ hA]
      linarith [(abs_le.mp (ha v)).2,csInf_le hg (Set.mem_range_self v)]
    linarith

namespace Experiment
variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

/-- A certificate valid on any successful path of the online optimizer. -/
theorem online_approved (F : Weights M → ℝ) (hF : ∀ v, F v ≤ 1)
    {A η : ℝ} (hA : 0 < A) (he : 0 ≤ η) (hs : 440 * (M:ℝ)^3 * η ≤ 1)
    (hl : E.totalOverlap E.meanLaw ≤ 2 * A) (hu : A ≤ 2 * E.totalOverlap E.meanLaw)
    (ha : ∀ v, |A * F v - (1 - E.powerIntegral E.meanLaw ((M:ℝ)+2) v)| ≤
      10 * η * E.totalOverlap E.meanLaw)
    (z : ℝ) (hz : z ∈ Set.Icc (sSup (Set.range F) - 6*η) (sSup (Set.range F) + 2*η)) :
    let y := max 0 (A * z - 2 * (22 * η) * A)
    FourierTests.Approved.{u} n M E.minimaxRisk E.mixtureConverse y ∧
      Transfer.Accurate E.minimaxRisk y ∧ 1 - y ≤ 3 * (1 - E.minimaxRisk) := by
  have hm := E.M_ge_two
  have h := optimized_difference (MW.start (show 0 < M by omega)) F _ hF hA ha
  have ht : |A * z - E.fourierConverse E.meanLaw| ≤
      22 * η * E.totalOverlap E.meanLaw := by
    rw [E.fourierConverse_eq,powerConverse]
    have he' : 0 ≤ η * A := mul_nonneg he hA.le
    have hu' := mul_le_mul_of_nonneg_left hu he
    rcases abs_le.mp h with ⟨h₁,h₂⟩
    exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hz.1 hA.le],
      by linarith [mul_le_mul_of_nonneg_left hz.2 hA.le]⟩
  exact (E.proposal E.meanLaw).2.2 E.meanLaw_spec.1 |>.2.2 (A * z) A
    (22*η) (by positivity) (by linarith) hl hu ht

end Experiment
end
end MinimaxTesting
