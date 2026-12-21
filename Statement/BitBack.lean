import Statement
import Statement.BitRealization

/-! Lift the backward kernel to a tree while retaining only positive branches. -/
set_option autoImplicit false
namespace MinimaxTesting.Cap
open Counts MinimaxTesting.Convolution
noncomputable section

variable {n C d B H R D W : ℕ} {w : Weights C} {c : Fin C → Option (Bin d)}

def StepRows (B D n : ℕ) (w : Weights C) (c : Fin C → Option (Bin d)) :=
  let g := grouped w c
  (∀ m < n, ∀ t, IntegerRow Finset.univ (D^(m+1)) B
      (fun k => g k * source (table g m) k t) (table g (m+1) t) (transition g m t)) ∧
    (∀ k, IntegerRow Finset.univ D B (part w c k) (g k) (within w c k))

theorem realize_back (hr : StepRows B D n w c) (s : State)
    (hs : 0 < table (grouped w c) n s)
    (L : (Fin n → Fin C) → (ℝ → ℝ) → ℝ)
    (hl : ∀ x, Realizes R B H (L x)) :
    Realizes R B (H + 2*n) (fun g => back R D w c n s (fun x => L x g)) := by
  induction n generalizing s with
  | zero =>
    rw [mul_zero,add_zero]
    exact hl default
  | succ n ih =>
    rw [show H + 2*(n+1) = H + 2*n + 1 + 1 by omega]
    let P := grouped w c
    let U (k : Bin d) (i : Fin C) (g : ℝ → ℝ) :=
      back R D w c n (prev k s) (fun x => L (Fin.cons i x) g)
    let V (k : Bin d) (g : ℝ → ℝ) :=
      retain R D (P k) * ∑ i, within w c k i * U k i g
    refine realize_row (hr.1 n (by omega) s) hs V ?_
    intro k _ hk
    obtain ⟨hp,ht,_⟩ := (transition_law (grouped_nonneg w c) n s).2.2 k hk
    refine realize_row (hr.2 k) hp (U k) ?_
    intro i _ _
    exact ih ⟨fun m h => hr.1 m (by omega),hr.2⟩ _ ht
      (fun x => L (Fin.cons i x)) (fun x => hl _)

theorem realize_word {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hr : StepRows B D n w c)
    (hx : IntegerRow (box d n) W B (Convolution.terminal (grouped w c) β t n)
      (total (grouped w c) β t n) (choose (grouped w c) β t n))
    (hs : 0 < total (grouped w c) β t n)
    (L : (Fin n → Fin C) → (ℝ → ℝ) → ℝ)
    (hl : ∀ x, Realizes R B H (L x)) :
    Realizes R B (H+2*n+1) (fun g => word R D W w c β t n (fun x => L x g)) := by
  refine realize_row hx hs (fun s g => back R D w c n s (fun x => L x g)) ?_
  intro s _ hs'
  exact realize_back hr s ((choose_law (grouped_nonneg w c) hβ ht n).2.2.2 s hs') L hl

end
end MinimaxTesting.Cap
