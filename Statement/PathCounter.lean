import Statement
import Statement.Short
import Statement.RadixCost

/-! One counted loop. Failed draws retain all their sampler and prefix
charges. Successful draws pay for decoding and the eager register update. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Path
open Prefix (Pairs)
open Short Register.Count

variable (a : Resource.Input) (pool : Table.Pool a.M a.d a.n) (A : Pairs a.M → ℕ → ℕ)

def next (u : Register a.M) (x : Data a.M a.d a.n) : Register a.M × ℕ :=
  let b := Radix.evaluate a.J x
  let g := step a.Q u b.1
  (g.1,b.2+g.2)

theorem next_spec (hm : 2 ≤ a.M) (u : Register a.M) (x : Data a.M a.d a.n) :
    (next a u x).1 = feed a.Q a.J (Radix.codes a.M a.d) u x ∧
    (next a u x).2 ≤ a.decode+a.gain := by
  have h := Radix.evaluate_spec hm a.J x
  simp only [next, step_spec, h.1]
  exact ⟨rfl,Nat.add_le_add h.2 (stepOps_le _ _)⟩

def run : (N : ℕ) → Register a.M → Input a.n a.B a.R N → Run (Register a.M)
  | 0, u, _ => ((some u,0),0)
  | N+1,u,x =>
    let s := measuredRaw pool A (x 0)
    match s.1.1 with
    | none => ((none,s.1.2),s.2+1)
    | some v =>
      let g := next a u v
      let t := run N g.1 (fun j => x j.succ)
      ((t.1.1,s.1.2+t.1.2),s.2+g.2+1+t.2)

def quota := a.draw+a.decode+a.gain+1

theorem run_spec (hm : 2 ≤ a.M) (N : ℕ) (u : Register a.M) (x : Input a.n a.B a.R N) :
    Fits (run a pool A N u x)
      (loop (raw pool A) (feed a.Q a.J (Radix.codes a.M a.d)) N u x) (N*quota a) := by
  induction N generalizing u with
  | zero => simp [Fits,run,loop]
  | succ N ih =>
    obtain ⟨he,hb⟩ := draw_spec a pool A (x 0)
    rw [run,loop,Nat.succ_mul,Nat.add_comm (N*quota a)]
    simp only [Fits,he]
    cases (raw pool A (x 0)).1 with
    | none =>
      exact ⟨rfl,by dsimp only; unfold quota; omega⟩
    | some v =>
      obtain ⟨hv,hg⟩ := next_spec a hm u v
      obtain ⟨h₁,h₂⟩ := ih (next a u v).1 (fun j => x j.succ)
      rw [hv] at h₁ h₂
      simp only [hv]
      constructor
      · rw [h₁]
      · unfold quota at *
        omega

end MinimaxTesting.Work.Path
