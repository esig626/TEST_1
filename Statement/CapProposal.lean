import Statement
import Statement.CapSteps

/-! Track bounded random integer attempts in every stage of the proposal. -/
set_option autoImplicit false
namespace MinimaxTesting.Cap
open MinimaxTesting.Convolution Prefix
noncomputable section
variable {C d M n R h : ℕ}

def word (R D W : ℕ) (w : Weights C) (c : Fin C → Option (Bin d))
    (β t : ℝ) (n : ℕ) (f : (Fin n → Fin C) → ℝ) : ℝ :=
  retain R W (total (grouped w c) β t n) *
    ∑ s ∈ box d n, choose (grouped w c) β t n s * back R D w c n s f

theorem word_bound (D W : ℕ) (w : Weights C) (c : Fin C → Option (Bin d))
    {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (n : ℕ)
    (f g : (Fin n → Fin C) → ℝ) (hc : ∀ x, Covers R h (f x) (g x)) :
    Covers R (h + 2*n + 1) (sample w c β t n f) (word R D W w c β t n g) := by
  unfold sample word
  apply Covers.once
  exact Covers.sum _ (choose_law (grouped_nonneg w c) hβ ht n).2.1
    fun s => back_bound D w c n s f g hc

variable (P : Proposal n M ((d+2)^M)) (e : Pairs M → Code M d)

def draw (R D W : ℕ) (β : ℝ) : Draw M :=
  fun f => retain R (2*W) P.mass *
    ∑ p, (pairWeight P e β p / P.mass) *
      word R D W (P.bin p) (pair (e p) p.1 p.2) β M n (fun x => f (P.z p x))

theorem draw_bound (D W : ℕ) {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (hz : Decodes P e β) (hp : 0 < P.mass)
    (f g : (Fin M → ℝ) → ℝ) (hc : ∀ z, Covers R h (f z) (g z)) :
    Covers R (h + (2*n + 2)) (drawPair P e β f) (draw P e R D W β g) := by
  rw [show h + (2*n+2) = h + 2*n + 1 + 1 by omega]
  unfold drawPair draw
  apply Covers.once
  refine Covers.sum _ (fun p => div_nonneg ((pooled_law P e hβ hz).1 p) hp.le) ?_
  intro p
  exact word_bound D W (P.bin p) _ hβ.1 (Nat.cast_nonneg M) n
    (fun x => f (P.z p x)) (fun x => g (P.z p x)) fun x => hc _

end
end MinimaxTesting.Cap
