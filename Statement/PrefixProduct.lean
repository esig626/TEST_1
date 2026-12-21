import Statement
import Statement.PrefixLaw
import Statement.FiniteOptimizer

/-! Propagate scalar prefix error through repeated draws, before any conditioning. -/
set_option autoImplicit false
namespace MinimaxTesting.Prefix
noncomputable section
variable {C : ℕ}

def pathMean (w : Weights C) (n : ℕ) (f : (Fin n → Fin C) → ℝ) : ℝ :=
  ∑ x : Fin n → Fin C, (∏ j, w.val (x j)) * f x

theorem pathMean_succ (w : Weights C) (n : ℕ) (f : (Fin (n+1) → Fin C) → ℝ) :
    pathMean w (n+1) f = MW.avg w (fun i => pathMean w n (fun x => f (Fin.cons i x))) := by
  let e : Fin C × (Fin n → Fin C) ≃ (Fin (n+1) → Fin C) := Fin.consEquiv (fun _ => Fin C)
  unfold pathMean MW.avg
  rw [← e.sum_comp (fun x => (∏ j, w.val (x j)) * f x), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_succ]
  change (w.val (Fin.cons (α := fun _ : Fin (n+1) => Fin C) i x 0) *
    ∏ j : Fin n, w.val (Fin.cons (α := fun _ : Fin (n+1) => Fin C) i x j.succ)) *
    f (Fin.cons i x) = _
  simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem avg_abs (w : Weights C) {g : Fin C → ℝ} {B : ℝ}
    (h : ∀ i, |g i| ≤ B) : |MW.avg w g| ≤ B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul, abs_of_nonneg (w.nonnegative _)]
  exact MW.avg_le w h

theorem pathMean_abs (w : Weights C) {B : ℝ} (n : ℕ) (f : (Fin n → Fin C) → ℝ)
    (h : ∀ x, |f x| ≤ B) : |pathMean w n f| ≤ B := by
  induction n with
  | zero =>
    simpa [pathMean] using h default
  | succ n ih =>
    rw [pathMean_succ]
    exact avg_abs w fun i => ih _ fun x => h (Fin.cons i x)

theorem avg_diff (w v : Weights C) {f g : Fin C → ℝ} {ε B L : ℝ}
    (hB : 0 ≤ B) (h : (∑ i, |w.val i - v.val i|) ≤ ε)
    (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |f i - g i| ≤ L) :
    |MW.avg w f - MW.avg v g| ≤ ε * B + L := by
  refine (abs_sub_le _ (MW.avg v f) _).trans (add_le_add ?_ ?_)
  · rw [MW.avg, MW.avg, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
  · have he : MW.avg v f - MW.avg v g = MW.avg v (fun i => f i - g i) := by
      simp only [MW.avg, mul_sub,Finset.sum_sub_distrib]
    rw [he]
    exact avg_abs v hg

theorem perturb (w v : Weights C) {ε B : ℝ} (hB : 0 ≤ B)
    (h : (∑ i, |w.val i - v.val i|) ≤ ε)
    (n : ℕ) (f : (Fin n → Fin C) → ℝ) (hf : ∀ x, |f x| ≤ B) :
    |pathMean w n f - pathMean v n f| ≤ n * (ε*B) := by
  induction n with
  | zero => simp [pathMean]
  | succ n ih =>
    rw [pathMean_succ,pathMean_succ,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ) * (ε*B))]
    exact avg_diff w v hB h
      (fun i => pathMean_abs w n _ fun x => hf (Fin.cons i x))
      (fun i => ih _ fun x => hf (Fin.cons i x))

theorem prefix_error (w : Weights C) {δ : ℝ} (hd : 0 ≤ δ)
    {a : ℕ → ℝ} (ha : close w δ a) {B : ℝ} (hB : 0 ≤ B)
    (n : ℕ) (f : (Fin n → Fin C) → ℝ) (hf : ∀ x, |f x| ≤ B) :
    |pathMean (law w hd ha) n f - pathMean w n f| ≤ n * (6 * C * δ * B) :=
  perturb _ _ hB (law_error w hd ha) n f hf

end
end MinimaxTesting.Prefix
