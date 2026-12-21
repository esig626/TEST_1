import Statement
import Statement.JointDecision
import Statement.CountsRounding

/-! The hypotheses about the one-observation oracle have witnesses for
every experiment. This makes no claim that arbitrary integrals are
computable. Each requested reply is a local rounding of a single input. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.Joint
open Prefix Counts Cap Pilot
noncomputable section
universe u

def Access : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)
    (b Q : ℕ), ∃ (p : Fin M → Fin M → ℝ) (z : Pairs M → ℕ → ℝ),
      (∀ i j, ∃ k : ℕ, k ≤ 2^b ∧ p i j = (k:ℝ)/2^b) ∧
      Reading E b p ∧ Replies E b Q z

theorem access : Access.{u} := by
  intro X ms M n E b Q
  let u := E.letterOverlap E.meanLaw
  have hl (i j : Fin M) : u i j ∈ Set.Icc (0:ℝ) 1 := by
    have hi := E.integrable_letterDensity E.meanLaw i
    have hj := E.integrable_letterDensity E.meanLaw j
    refine ⟨E.letterOverlap_nonneg _ _ _,?_⟩
    exact (integral_mono (hi.inf hj) hi (fun x => min_le_left _ _)).trans_eq
      (E.integral_letterDensity E.meanLaw E.meanLaw_spec.1 i)
  have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by constructor <;> norm_num
  let p := fun i j => (dyadicDigit b 0 (u i j):ℝ) / 2^b
  have hp (i j) := digit_spec b (x := u i j) hz (hl i j) (by simp)
  let s := digits n M b Q
  let d := levels n M b Q
  let B := fun i => bins E (Power.ratio (n*Q)) (Work.Radix.codes M d i)
  let z := fun i => replies s ((d+2)^M) 0 (cdf (B i))
  have hc (i) := replies_spec (s := s) (B i) hz (cdf (B i)) (by intros; simp)
  exact ⟨p,z,fun i j => ⟨_,(hp i j).1,rfl⟩,fun i j _ => (hp i j).2,
    fun i => (hc i).2,fun i _ => (hc i).1⟩

end
end MinimaxTesting.Joint
