import Statement
import Statement.CapProposal

/-! Stopping at the first draw failure loses at most one rejection budget
per categorical choice. Success includes the terminal validity test. -/
set_option autoImplicit false
open scoped Classical
namespace MinimaxTesting.Cap
open Prefix MinimaxTesting.Convolution
noncomputable section
variable {d M n R : ℕ} (P : Proposal n M ((d+2)^M)) (e : Pairs M → Code M d)
  {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1)
  (hz : Decodes P e β) (hp : 0 < P.mass)
  (next : Weights M → (Fin M → ℝ) → Weights M)
  (cost : Weights M → (Fin M → ℝ) → ℝ) (ok : ℝ → Prop)

include hz hβ hp in
theorem run_bound (R D W N : ℕ) (w : Weights M) (y : ℝ) :
    Covers R (N * (2*n+2)) (run (drawPair P e β) next cost ok N w y)
      (run (draw P e R D W β) next cost ok N w y) := by
  induction N generalizing w y with
  | zero =>
    rw [run,run,zero_mul]
    exact ⟨by split <;> norm_num,by simp,le_rfl⟩
  | succ N ih =>
    rw [Nat.succ_mul,run,run]
    exact draw_bound P e D W hβ hz hp _ _ (fun z => ih _ _)

include hz hβ hp in
theorem complement (N : ℕ) (w : Weights M) (y : ℝ) :
    run (drawPair P e β) next cost ok N w y +
      run (drawPair P e β) next cost (fun v => ¬ok v) N w y = 1 := by
  induction N generalizing w y with
  | zero =>
    by_cases h : ok y <;> simp [run,h]
  | succ N ih =>
    rw [run,run,drawPair_law P e hβ hz hp,drawPair_law P e hβ hz hp,
      MW.avg,MW.avg,← Finset.sum_add_distrib]
    refine Eq.trans ?_ (P.weights hp).sum_one
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add,ih,mul_one]

theorem loss (R H : ℕ) : 1 - (H:ℝ) / 2^R ≤ fraction R ^ H := by
  have hf := (fraction_mem R).1
  have h := one_add_mul_le_pow (show -2 ≤ fraction R - 1 by linarith) H
  rw [show 1 + (fraction R - 1) = fraction R by ring] at h
  apply le_trans _ h
  unfold fraction
  exact le_of_eq (by ring)

include hz hβ hp in
theorem failure (R D W N : ℕ) (w : Weights M) (y : ℝ) {ε : ℝ}
    (h : run (drawPair P e β) next cost (fun v => ¬ok v) N w y ≤ ε) :
    1 - run (draw P e R D W β) next cost ok N w y ≤
      ε + ((N*(2*n+2) : ℕ) : ℝ) / 2^R := by
  have hc := run_bound P e hβ hz hp next cost ok R D W N w y
  have h1 := complement P e hβ hz hp next cost ok N w y
  have hu : run (drawPair P e β) next cost ok N w y ≤ 1 := by
    have hn := (run_bound P e hβ hz hp next cost (fun v => ¬ok v) R D W N w y).pos
    linarith
  have hf := (loss R (N*(2*n+2)))
  have hl := (mul_le_mul_of_nonneg_right hf hc.pos).trans hc.lo
  have ht := mul_le_mul_of_nonneg_left hu
    (show (0:ℝ) ≤ ((N*(2*n+2) : ℕ) : ℝ) / 2^R by positivity)
  linarith

end
end MinimaxTesting.Cap
