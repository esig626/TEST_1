import Statement
import Statement.SamplingRisk

/-! The actual score of the supplied experiment is approximated on
each successful path. Precision can increase beyond the four-test threshold. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting
noncomputable section
universe u
namespace Experiment
variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

def direct (η y : ℝ) : Prop :=
  let T := E.fourierConverse E.meanLaw
  y ≤ T ∧ T - y ≤ 110 * η * (M:ℝ)^2 * E.minimaxRisk ∧
    T - y ≤ 220 * η * (M:ℝ)^2 * T ∧ T - y ≤ E.minimaxRisk/(4*M)

theorem direct_score (F : Weights M → ℝ) (hF : ∀ v, F v ≤ 1)
    {A η : ℝ} (hA : 0 < A) (he : 0 ≤ η) (hs : 440 * (M:ℝ)^3 * η ≤ 1)
    (hl : E.totalOverlap E.meanLaw ≤ 2 * A) (hu : A ≤ 2 * E.totalOverlap E.meanLaw)
    (ha : ∀ v, |A * F v - (1 - E.powerIntegral E.meanLaw ((M:ℝ)+2) v)| ≤
      10 * η * E.totalOverlap E.meanLaw)
    (z : ℝ) (hz : z ∈ Set.Icc (sSup (Set.range F) - 6*η) (sSup (Set.range F) + 2*η)) :
    let y := max 0 (A * z - 2 * (22 * η) * A)
    E.direct η y := by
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
  let T := E.fourierConverse E.meanLaw
  have hc : FourierTests.Cell.{u} n M E.minimaxRisk E.mixtureConverse T :=
    ⟨X,inferInstance,E,E.meanLaw,E.meanLaw_spec.1,rfl,rfl,rfl⟩
  have h0 := (Transfer.interval (FourierTests.cell_tests hc).2.1).1
  have hp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hr := E.minimaxRisk_mem.1
  have hb : E.totalOverlap E.meanLaw ≤ (M:ℝ)^2 * E.minimaxRisk :=
    (E.totalOverlap_bounds E.meanLaw E.meanLaw_spec.1).2.trans
      (mul_le_mul_of_nonneg_right (by nlinarith : (M:ℝ) * (M - 1) ≤ (M:ℝ)^2) hr)
  have hx := abs_le.mp ht
  let y := max 0 (A * z - 2 * (22 * η) * A)
  change -_ ≤ A * z - T ∧ A * z - T ≤ _ at hx
  have hd : T - y ≤ 110 * η * (M:ℝ)^2 * E.minimaxRisk := by
    have hi := mul_le_mul_of_nonneg_left hb (show 0 ≤ 110 * η by positivity)
    unfold y
    linarith [mul_le_mul_of_nonneg_left hu he,le_max_right 0 (A * z - 2 * (22 * η) * A)]
  refine ⟨max_le h0 ?_,hd,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hl he]
  · have hh : E.minimaxRisk ≤ 2*T := by
      nlinarith [(Transfer.interval (FourierTests.cell_tests hc).2.1).2.2.1, sq_nonneg T]
    exact hd.trans ((mul_le_mul_of_nonneg_left hh (show 0 ≤ 110*η*(M:ℝ)^2 by positivity)).trans_eq
      (by ring))
  · refine hd.trans ?_
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_right hs hr using 1 <;> ring

end Experiment
end
end MinimaxTesting
