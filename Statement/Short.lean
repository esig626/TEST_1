import Statement
import Statement.ShortLoop
import Statement.ShortCount

/-! Pathwise sampler work on all finite tapes, independently of the
distributional hypotheses needed to analyze the law of the output. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Short
open MinimaxTesting.Interval
open Prefix (Pairs Code)

def Guarantees : Prop :=
  (∀ C B R : ℕ, ∀ w : Fin C → ℕ, ∀ x : Random.Tape B R,
    Agrees C R (scan w x) (pick w x) ∧ Accounting w (scan w x)) ∧
  (∀ ι : Type, ∀ C B R : ℕ, ∀ e : Fin C ≃ ι, ∀ w : ι → ℕ, ∀ x : Random.Tape B R,
    Agrees C R (choose e w x) (select e w x) ∧
      Accounting (fun i => w (e i)) (choose e w x)) ∧
  (∀ B R : ℕ, ∀ A : ℕ → ℕ, ∀ a : Cache, ∀ l r : ℕ, ∀ x : Random.Tape B R,
    let y := (call a l r x).run A
    y.1.2 ≤ R ∧ y.2.length ≤ Nat.clog 2 (r-l)) ∧
  (∀ a : Resource.Input, ∀ B : ℕ, ∀ Q : Table.Pool a.M a.d a.n,
    ∀ A : Pairs a.M → ℕ → ℕ, ∀ x : DrawBits a.n B a.R,
      (measuredRaw Q A x).1 = raw Q A x ∧ (measuredRaw Q A x).2 ≤ a.draw) ∧
  ∀ a : Resource.Input, ∀ B : ℕ, ∀ e : Pairs a.M → Code a.M a.d,
    ∀ A : Pairs a.M → ℕ → ℕ, ∀ Q : Table.Pool a.M a.d a.n, ∀ x : Input a.n B a.R a.N,
      (measuredProgram a e A Q x).1 = program a.Q a.J e A Q a.N x ∧
      (measuredProgram a e A Q x).2 ≤ a.N*a.draw

theorem guarantees : Guarantees := by
  refine ⟨?_,?_,fun _ _ => call_cost,fun a _ => draw_spec a,fun a _ => program_spec a⟩
  · intro C B R w x
    exact ⟨scan_spec w x,accounting w (scan_spec w x)⟩
  · intro ι C B R e w x
    exact ⟨choose_spec e w x,accounting _ (choose_spec e w x)⟩

end MinimaxTesting.Work.Short
