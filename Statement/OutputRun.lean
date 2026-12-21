import Statement
import Statement.OutputDraw

/-! Representation of a finite run by an expectation on its terminal accumulator. -/
set_option autoImplicit false
open scoped Classical
namespace MinimaxTesting.Cap
open Prefix
noncomputable section

variable {M : ℕ}
    (L : Draw M)
    (next : Weights M → (Fin M → ℝ) → Weights M)
    (cost : Weights M → (Fin M → ℝ) → ℝ)

def terminal : ℕ → Weights M → ℝ → (ℝ → ℝ) → ℝ
  | 0, _, y, f => f y
  | t+1, w, y, f =>
    L fun z => terminal t (next w z) (y + cost w z) f

theorem terminal_discrete (h : Discrete L) (N : ℕ) (w : Weights M) (y : ℝ) :
    Discrete (terminal L next cost N w y) := by
  induction N generalizing w y with
  | zero => exact Discrete.point y
  | succ N ih =>
    exact h.bind (fun z => terminal L next cost N (next w z) (y + cost w z)) (fun _ => ih _ _)

theorem terminal_event (ok : ℝ → Prop) (N : ℕ) (w : Weights M) (y : ℝ) :
    terminal L next cost N w y (fun z => if ok z then 1 else 0) =
    run L next cost ok N w y := by
  induction N generalizing w y with
  | zero => rfl
  | succ N ih =>
    rw [terminal,run]
    exact congrArg L (funext fun _ => ih _ _)

open MinimaxTesting.Convolution (Decodes)
variable {d n : ℕ}

theorem terminal_bound (P : Proposal n M ((d+2)^M)) (e : Pairs M → Code M d)
    {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (hz : Decodes P e β)
    (hp : 0 < P.mass) (R D W N : ℕ) (w : Weights M) (y : ℝ) :
    terminal (draw P e R D W β) next cost N w y (fun _ => 1) ≤ 1 := by
  have hc := run_bound P e hβ hz hp next cost (fun _ => True) R D W N w y
  have hf := run_bound P e hβ hz hp next cost (fun _ => ¬True) R D W N w y
  have he := complement P e hβ hz hp next cost (fun _ => True) N w y
  have ht := terminal_event (draw P e R D W β) next cost (fun _ => True) N w y
  simp only [ite_true] at ht
  rw [ht]
  linarith [hc.hi,hf.pos]

end
end MinimaxTesting.Cap
