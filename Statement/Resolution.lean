import Statement
import Statement.Execution
import Statement.JointGrid
import Statement.JointAccess

/-! Complete execution export. Retain the full type of the earlier
component theorem. The arithmetic model charges one-observation access
separately. Numerical success is a probability statement. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting
open Work.Path Prefix
universe u

def Components : Prop :=
    Experiment.OrderClaims.{u} ∧ Pilot.ScreenClaims.{u} ∧ Pilot.GridClaims.{u} ∧
    Cap.AccuracyClaims.{u} ∧ Interval.PairClaims ∧ Table.Assembly.{u} ∧
    Work.ProgramClaims.{u} ∧ Work.Register.Guarantees ∧ Work.Radix.Guarantees ∧
    Resource.Input.Measured ∧ Resource.Input.Payment ∧ Work.Short.Guarantees ∧ Pilot.Joint.{u}

def PathClaims : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)
    (b K Q : ℕ), 0 < K → granularity M ≤ Q →
    ∀ i j, i ≠ j → (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j →
    ∀ z, Pilot.Replies E b Q z → Delivered E b K Q z

def DecisionClaims : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)
    (s L Q : ℕ), 0 < L → granularity M ≤ Q →
    ∀ (p : Fin M → Fin M → ℝ) (z : Pairs M → ℕ → ℝ),
    (Joint.Reading E (s+2) p → Joint.Promise E s →
      (¬Joint.low (s+2) p → Pilot.Replies E (s+2) Q z) →
      Joint.Works E (s+2) L Q p z False) ∧
    (let b := Pilot.bits n M s
     Joint.Reading E b p → (¬Joint.low b p → Pilot.Replies E b Q z) →
      Joint.Works E b L Q p z (Joint.low b p))

theorem resolution :
    Components.{u} ∧ Joint.Access.{u} ∧ PathClaims.{u} ∧ DecisionClaims.{u} ∧
      Joint.JointGrid.{u} := by
  refine ⟨execution,Joint.access,delivered,?_,Joint.joint_grid⟩
  intro X ms M n E s L Q hl hq p z
  exact ⟨Joint.fixed E s L Q hl hq p z, Joint.free E s L Q hl hq p z⟩

end MinimaxTesting
