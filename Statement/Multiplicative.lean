import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite horizon regret with arbitrary deterministic answer-dependent gains. -/
set_option autoImplicit false

namespace MinimaxTesting.MW
noncomputable section
variable {M : ℕ}

def avg (w : Weights M) (g : Fin M → ℝ) : ℝ := ∑ i, w.val i * g i

theorem avg_nonneg (w : Weights M) {g : Fin M → ℝ} (hg : ∀ i, 0 ≤ g i) :
    0 ≤ avg w g :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (w.nonnegative i) (hg i))

def step (w : Weights M) (g : Fin M → ℝ) (hg : ∀ i, 0 ≤ g i) (α : ℝ) (hα : 0 < α) :
    Weights M where
  val i := w.val i * (1 + α * g i) / (1 + α * avg w g)
  nonnegative i := by
    have hw := w.nonnegative i
    have h := hg i
    have hn := avg_nonneg w hg
    positivity
  sum_one := by
    have hn := avg_nonneg w hg
    have hd : 0 < 1 + α * avg w g := by positivity
    rw [← Finset.sum_div, div_eq_iff hd.ne', one_mul]
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, w.sum_one, avg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem step_pos (w : Weights M) (g : Fin M → ℝ) (hg : ∀ i, 0 ≤ g i)
    (α : ℝ) (hα : 0 < α) (i : Fin M) (hw : 0 < w.val i) :
    0 < (step w g hg α hα).val i := by
  have hn := avg_nonneg w hg
  have hi := hg i
  unfold step
  dsimp only
  positivity

theorem log_lower {x η : ℝ} (hx : 0 ≤ x) (hη : x ≤ η) :
    (1 - η) * x ≤ Real.log (1 + x) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx)
  rw [le_div_iff₀ (by positivity : 0 < x + 2)]
  have he : 1 - η ≤ 1 - x := by linarith
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hx)
    (show 0 ≤ x+2 by positivity)
  nlinarith [show 0 ≤ x^3 by positivity]

theorem log_step (w : Weights M) (g : Fin M → ℝ) (hg : ∀ i, 0 ≤ g i)
    (α : ℝ) (hα : 0 < α) (i : Fin M) (hw : 0 < w.val i)
    {η : ℝ} (hη : α * g i ≤ η) :
    α * ((1-η) * g i - avg w g) ≤
      Real.log ((step w g hg α hα).val i) - Real.log (w.val i) := by
  have hi := hg i
  have hn := avg_nonneg w hg
  have hl := log_lower (mul_nonneg hα.le hi) hη
  have hu := Real.log_le_sub_one_of_pos (show 0 < 1 + α * avg w g by positivity)
  change _ ≤ Real.log (w.val i * (1 + α * g i) / (1 + α * avg w g)) - _
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hw.ne' (by positivity)]
  linarith

theorem one_step (w v : Weights M) (g : Fin M → ℝ) (hg : ∀ i, 0 ≤ g i)
    (α : ℝ) (hα : 0 < α) (hw : ∀ i, 0 < w.val i)
    {η : ℝ} (hη : ∀ i, α * g i ≤ η) :
    α * ((1-η) * avg v g - avg w g) ≤
      avg v (fun i => Real.log ((step w g hg α hα).val i)) -
      avg v (fun i => Real.log (w.val i)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (log_step w g hg α hα i (hw i) (hη i)) (v.nonnegative i))
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, v.sum_one, one_mul] at h
  unfold avg at *
  simp_rw [mul_sub, Finset.mul_sum] at h ⊢
  convert h using 1
  ring_nf


/-- The gains may depend on all previous updates. -/
theorem regret (w : ℕ → Weights M) (g : ℕ → Fin M → ℝ)
    (hg : ∀ t i, 0 ≤ g t i) (α : ℝ) (hα : 0 < α)
    (hi : ∀ i, (w 0).val i = (M : ℝ)⁻¹)
    (hs : ∀ t, w (t+1) = step (w t) (g t) (hg t) α hα)
    {η : ℝ} (hη : ∀ t i, α * g t i ≤ η)
    (v : Weights M) (N : ℕ) :
    α * ∑ t ∈ Finset.range N, ((1-η) * avg v (g t) - avg (w t) (g t)) ≤ Real.log M := by
  let h (t : ℕ) := avg v (fun i => Real.log ((w t).val i))
  have hw (t : ℕ) (i : Fin M) : 0 < (w t).val i := by
    induction t with
    | zero =>
      rw [hi]
      exact inv_pos.mpr (by exact_mod_cast (show 0 < M from lt_of_le_of_lt (Nat.zero_le _) i.isLt))
    | succ t ih =>
      rw [hs]
      exact step_pos _ _ _ _ _ i ih
  have he (t : ℕ) : α * ((1-η) * avg v (g t) - avg (w t) (g t)) ≤ h (t+1) - h t := by
    unfold h
    rw [hs t]
    exact one_step _ _ _ _ _ _ (hw t) (hη t)
  have h0 : h 0 = -Real.log M := by
    unfold h avg
    simp_rw [hi, Real.log_inv, ← Finset.sum_mul, v.sum_one, one_mul]
  have hn : h N ≤ 0 := by
    refine Finset.sum_nonpos fun i hi' => mul_nonpos_of_nonneg_of_nonpos (v.nonnegative i)
      (Real.log_nonpos (hw N i).le ?_)
    exact (Finset.single_le_sum (f := (w N).val) (fun j _ => (w N).nonnegative j)
      hi').trans_eq (w N).sum_one
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (fun t _ => he t)) ?_
  rw [Finset.sum_range_sub h, h0]
  linarith

end
end MinimaxTesting.MW
