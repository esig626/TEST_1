import Statement
import Statement.OnlineStep

/-! Finite probability of leaving a prescribed interval under fresh independent draws. -/
set_option autoImplicit false
namespace MinimaxTesting.MW
noncomputable section
variable {M D : ℕ}

def failure (π : Weights D) (next : Weights M → Fin D → Weights M)
    (cost : Weights M → Fin D → ℝ) (l u : ℝ) : ℕ → Weights M → ℝ → ℝ
  | 0, _, y => if y < l ∨ u < y then 1 else 0
  | t+1, w, y => avg π fun i => failure π next cost l u t (next w i) (y + cost w i)

theorem avg_combine (π : Weights D) (f g k : Fin D → ℝ) (β c : ℝ)
    (h : ∀ i, β * k i ≤ f i + g i + c) :
    β * avg π k ≤ avg π f + avg π g + c := by
  have he : avg π (fun i => β * k i) ≤ avg π (fun i => f i + g i) + c :=
    avg_bound π h
  have hβ : β * avg π k = avg π (fun i => β * k i) := by
    rw [avg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hβ]
  simpa only [avg, mul_add, Finset.sum_add_distrib] using he

theorem tail (π : Weights D) (next : Weights M → Fin D → Weights M)
    (cost : Weights M → Fin D → ℝ) (l u : ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (V : Weights M → ℝ) (hV : ∀ w, (∀ i, 0 < w.val i) → V w ≤ 0)
    (hp : ∀ w, (∀ i, 0 < w.val i) → ∀ i j, 0 < (next w i).val j)
    (f : Fin D → ℝ) (g : Weights M → Fin D → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ w i, g w i ∈ Set.Icc (0 : ℝ) 1)
    (η p : ℝ) (hu : ∀ w, avg π (g w) ≤ p)
    (hs : ∀ w, (∀ i, 0 < w.val i) → ∀ i, f i - 3*η + V w ≤ cost w i + V (next w i)
      ∧ cost w i ≤ g w i + η)
    (t : ℕ) (w : Weights M) (hw : ∀ i, 0 < w.val i) (y a b : ℝ)
    (h1 : l + β + a ≤ y + V w + t * (avg π f - 3*η))
    (h2 : y + t * (p + η) ≤ u - β + b) :
    β^2 * failure π next cost l u t w y ≤ a^2 + b^2 + 2*t := by
  induction t generalizing w y a b with
  | zero =>
    simp only [failure, Nat.cast_zero, zero_mul, add_zero, mul_zero] at *
    split
    · next bad =>
        rw [mul_one]
        rcases bad with hl|hr
        · have hh : a ≤ -β := by linarith [hV w hw]
          nlinarith [sq_nonneg b]
        · have hh : β ≤ b := by linarith
          nlinarith [sq_nonneg a]
    · simp only [mul_zero]
      positivity
  | succ t ih =>
    rw [failure]
    have hc := avg_combine π (fun i => (a + (f i - avg π f))^2)
      (fun i => (b + (g w i - avg π (g w)))^2)
      (fun i => failure π next cost l u t (next w i) (y + cost w i)) (β^2) (2*t) (by
        intro i
        rw [Nat.cast_succ] at h1 h2
        exact ih (next w i) (hp w hw i) (y + cost w i)
          (a + (f i - avg π f)) (b + (g w i - avg π (g w)))
          (by linarith [(hs w hw i).1]) (by linarith [(hs w hw i).2, hu w]))
    refine hc.trans ?_
    rw [Nat.cast_succ]
    linarith [shift_square π f hf a, shift_square π (g w) (hg w) b]

end
end MinimaxTesting.MW
