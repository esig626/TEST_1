import Statement
import Statement.ShortDraw
import Statement.WorkProgram

/-! The sampler work for one execution of the optimizer. Register updates,
initialization and table preparation have separate schedules. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Short
open Prefix (Pairs Code)
variable {α σ ι : Type} {B : ℕ}

def measuredLoop (a : σ → Run α) (update : ι → α → ι) :
    (N : ℕ) → ι → (Fin N → σ) → Run ι
  | 0, i, _ => ((some i,0),0)
  | N+1, i, x =>
    let s := a (x 0)
    match s.1.1 with
    | none => ((none,s.1.2),s.2)
    | some v =>
      let t := measuredLoop a update N (update i v) (fun j => x j.succ)
      ((t.1.1,s.1.2+t.1.2),s.2+t.2)

theorem loop_spec {a : σ → Run α} {b : σ → Result α} {q : ℕ}
    (update : ι → α → ι) (h : ∀ x, Fits (a x) (b x) q)
    (N : ℕ) (i : ι) (x : Fin N → σ) :
    Fits (measuredLoop a update N i x) (loop b update N i x) (N*q) := by
  induction N generalizing i with
  | zero => simp [Fits,measuredLoop,loop]
  | succ N ih =>
    obtain ⟨he,hb⟩ := h (x 0)
    rw [measuredLoop,loop,Nat.succ_mul,Nat.add_comm (N*q)]
    simp only [Fits,he]
    cases (b (x 0)).1 with
    | none => exact ⟨rfl,hb.trans (Nat.le_add_right _ _)⟩
    | some v =>
      obtain ⟨hv,hu⟩ := ih (update i v) (fun j => x j.succ)
      simp only [hv]
      exact ⟨trivial,Nat.add_le_add hb hu⟩

def measuredProgram (a : Resource.Input) (e : Pairs a.M → Code a.M a.d)
    (A : Pairs a.M → ℕ → ℕ) (Q : Table.Pool a.M a.d a.n) :
    Input a.n B a.R a.N → Run (Register a.M) :=
  measuredLoop (measuredRaw Q A) (feed a.Q a.J e) a.N (init a.M)

theorem program_spec (a : Resource.Input) (e : Pairs a.M → Code a.M a.d)
    (A : Pairs a.M → ℕ → ℕ) (Q : Table.Pool a.M a.d a.n) (x : Input a.n B a.R a.N) :
    Fits (measuredProgram a e A Q x) (program a.Q a.J e A Q a.N x) (a.N*a.draw) :=
  loop_spec (feed a.Q a.J e) (draw_spec a Q A) a.N (init a.M) x

end MinimaxTesting.Work.Short
