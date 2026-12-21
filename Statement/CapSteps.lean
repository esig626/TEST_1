import Statement
import Statement.Retention

/-! A multiplicative bound on expectations of nonnegative tests across adaptive draws. -/
set_option autoImplicit false
namespace MinimaxTesting.Cap
open MinimaxTesting.Convolution
noncomputable section

structure Covers (R h : ℕ) (x y : ℝ) : Prop where
  pos : 0 ≤ x
  lo : fraction R ^ h * x ≤ y
  hi : y ≤ x

variable {R h : ℕ} {x y : ℝ}

theorem Covers.nonneg (c : Covers R h x y) : 0 ≤ y :=
  (mul_nonneg (pow_nonneg (fraction_mem R).1 _) c.pos).trans c.lo

theorem Covers.once (c : Covers R h x y) (D : ℕ) (t : ℝ) :
    Covers R (h+1) x (retain R D t * y) := by
  have hk : retain R D t ∈ Set.Icc (fraction R) 1 := keep_mem R _
  refine ⟨c.pos, ?_, (mul_le_of_le_one_left c.nonneg hk.2).trans c.hi⟩
  rw [pow_succ', mul_assoc]
  exact mul_le_mul hk.1 c.lo (mul_nonneg (pow_nonneg (fraction_mem R).1 _) c.pos)
    ((fraction_mem R).1.trans hk.1)

theorem Covers.sum {ι : Type*} (s : Finset ι) {w f g : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (c : ∀ i, Covers R h (f i) (g i)) :
    Covers R h (∑ i ∈ s, w i * f i) (∑ i ∈ s, w i * g i) := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (c i).pos, ?_,
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (c i).hi (hw i)⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left (c i).lo (hw i))

variable {C d : ℕ}

def back (R D : ℕ) (w : Weights C) (c : Fin C → Option (Bin d)) :
    (n : ℕ) → State → ((Fin n → Fin C) → ℝ) → ℝ
  | 0, _, f => f default
  | n+1, s, f =>
    retain R (D^(n+1)) (table (grouped w c) (n+1) s) *
      ∑ k, transition (grouped w c) n s k *
        (retain R D (grouped w c k) * ∑ i, within w c k i *
          back R D w c n (prev k s) (fun x => f (Fin.cons i x)))

theorem back_bound (D : ℕ) (w : Weights C) (c : Fin C → Option (Bin d))
    (n : ℕ) (s : State) (f g : (Fin n → Fin C) → ℝ)
    (hc : ∀ x, Covers R h (f x) (g x)) :
    Covers R (h + 2*n) (backward w c n s f) (back R D w c n s g) := by
  induction n generalizing s with
  | zero => simpa only [backward, back, mul_zero, add_zero] using hc default
  | succ n ih =>
    rw [backward,back,show h + 2*(n+1) = h + 2*n + 1 + 1 by omega]
    apply Covers.once
    refine Covers.sum _ (fun k => (transition_law (grouped_nonneg w c) n s).1 k) ?_
    intro k
    apply Covers.once
    exact Covers.sum _ (within_law w c k).1 fun i =>
      ih (prev k s) (fun x => f (Fin.cons i x)) (fun x => g (Fin.cons i x))
        (fun x => hc (Fin.cons i x))

end
end MinimaxTesting.Cap
