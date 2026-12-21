import Statement
import Statement.WorkRow
import Statement.OutputRun

/-! One trace for the whole adaptive iteration. Calls are counted even at
the first failure. The update and state are parameters of the algorithm. -/
set_option autoImplicit false
namespace MinimaxTesting.Work
open Tapes
variable {α σ ι : Type} {M : ℕ}

def loop (a : σ → Result α) (update : ι → α → ι) :
    (N : ℕ) → ι → (Fin N → σ) → Result ι
  | 0, i, _ => (some i,0)
  | N+1, i, x =>
    let r := a (x 0)
    match r.1 with
    | none => (none,r.2)
    | some v =>
      let t := loop a update N (update i v) (fun j => x j.succ)
      (t.1,r.2 + t.2)

theorem loop_cost {a : σ → Result α} (update : ι → α → ι) {q : ℕ} (h : ∀ x, (a x).2 ≤ q)
    (N : ℕ) (i : ι) (x : Fin N → σ) : (loop a update N i x).2 ≤ N*q := by
  induction N generalizing i with
  | zero => simp [loop]
  | succ N ih =>
    rw [loop,Nat.succ_mul,Nat.add_comm (N*q)]
    dsimp only
    cases he : (a (x 0)).1 with
    | none => exact (h _).trans (Nat.le_add_right _ _)
    | some v => exact Nat.add_le_add (h _) (ih _ _)

variable [Fintype σ] [Nonempty σ]

theorem loop_runs {a : σ → Result α} (update : ι → α → ι)
    (value : ι → ℝ) (z : α → Fin M → ℝ)
    {q : ℕ} {L : Prefix.Draw M} (h : Runs (observe z a) q L)
    (next : Weights M → (Fin M → ℝ) → Weights M)
    (cost : Weights M → (Fin M → ℝ) → ℝ)
    (rep : ι → Weights M → ℝ → Prop)
    (hv : ∀ i w y, rep i w y → value i = y)
    (hs : ∀ i w y, rep i w y → ∀ v,
      rep (update i v) (next w (z v)) (y + cost w (z v)))
    (N : ℕ) (i : ι) (w : Weights M) (y : ℝ) (hi : rep i w y) :
    Runs (observe value (loop a update N i)) (N*q) (Cap.terminal L next cost N w y) := by
  refine ⟨loop_cost update (a := a) h.1 N i,?_⟩
  intro f
  induction N generalizing i w y with
  | zero =>
    simp only [loop,observe,Option.map_some,reward,mean_const,Cap.terminal,hv i w y hi]
  | succ N ih =>
    let e : σ × (Fin N → σ) ≃ (Fin (N+1) → σ) := Fin.consEquiv (fun _ => σ)
    let F := fun v => Cap.terminal L next cost N (next w v) (y + cost w v) f
    rw [split_mean e.symm,Cap.terminal,← h.2 F]
    apply congrArg mean
    funext x
    change mean (fun t : Fin N → σ => reward f
      ((loop a update (N+1) i (Fin.cons x t)).1.map value)) =
        reward F ((a x).1.map z)
    simp only [loop,Fin.cons_zero,Fin.cons_succ]
    cases he : (a x).1 with
    | none => simp [reward,mean_const]
    | some v =>
      simp only [Option.map_some,reward]
      exact ih _ _ _ (hs i w y hi v)

end MinimaxTesting.Work
