import Statement
import Statement.MaskExpansion
import Mathlib.Data.Nat.Choose.Cast

/-! Finite binomial tail bounds normalized by the coefficient of the two-word event. -/

set_option autoImplicit false
open Finset
open scoped Classical

namespace MinimaxTesting.Mask
noncomputable section

variable {n : ℕ} {b a q : ℝ}

theorem bin_pos (hb : 0 < b) (ha : 0 < a) {k : ℕ} (hk : k ≤ n) :
    0 < bin b a n k := by
  have hc := Nat.choose_pos hk
  unfold bin
  positivity

private theorem bin_odds (hb : 0 < b) (a : ℝ) {k : ℕ} (hk : k ≤ n) :
    bin b a n k = n.choose k * b^n * (a/b)^k := by
  rw [bin, div_pow, show b^n = b^(n-k) * b^k by rw [← pow_add, Nat.sub_add_cancel hk]]
  field_simp

private theorem choose_bound (n k : ℕ) :
    (n.choose (k+2) : ℝ) * (k+2).factorial ≤ (n.choose 2 : ℝ) * 2 * n^k := by
  have h : (k+2).choose 2 * k.factorial * 2 = (k+2).factorial :=
    Nat.add_choose_mul_factorial_mul_factorial k 2
  have ht := (Nat.descFactorial_le_pow (n-2) k).trans
    (Nat.pow_le_pow_left (Nat.sub_le n 2) k)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at ht
  have he : n.choose (k+2) * (k+2).factorial ≤ n.choose 2 * 2 * n^k := by
    calc
      _ = (n.choose (k+2) * (k+2).choose 2) * k.factorial * 2 := by rw [← h]; ring
      _ = n.choose 2 * 2 * (k.factorial * (n-2).choose k) := by
        rw [Nat.choose_mul (by omega : 2 ≤ k+2), Nat.add_sub_cancel]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  exact_mod_cast he

/-- Factorial decay after factoring off the two-word coefficient. -/
theorem bin_ratio (hb : 0 < b) (ha : 0 < a) {k : ℕ} (hk : k+2 ≤ n) :
    bin b a n (k+2) ≤ bin b a n 2 * (2 * ((n : ℝ) * a / b)^k / (k+2).factorial) := by
  rw [bin_odds hb a hk, bin_odds hb a (show 2 ≤ n by omega), ← mul_div_assoc]
  have hf : 0 < ((k+2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply (le_div_iff₀ hf).mpr
  have h := mul_le_mul_of_nonneg_right (choose_bound n k)
    (show 0 ≤ b^n * (a/b)^(k+2) by positivity)
  rw [mul_div_assoc, mul_pow]
  convert h using 1 <;> ring

private theorem choose_lower (hn : 2 ≤ n) :
    (n : ℝ)^2 ≤ 4 * n.choose 2 := by
  rw [Nat.cast_choose_two]
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

private theorem bin_scale (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) :
    b^n * ((n : ℝ) * a / b)^2 ≤ 4 * bin b a n 2 := by
  rw [bin_odds hb a hn, mul_div_assoc, mul_pow]
  have h := mul_le_mul_of_nonneg_right (choose_lower hn)
    (show 0 ≤ b^n * (a/b)^2 by positivity)
  convert h using 1 <;> ring

private theorem low_terms (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    {z m : ℝ} (hz : z ≤ 1) (hm : m ≤ q) :
    b^n * z + bin b a n 1 * m ≤
    bin b a n 2 * (4 / ((n : ℝ) * a / b)^2 + 4*q / ((n : ℝ)*a/b)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw := bin_scale hn hb ha
  rw [mul_add (bin b a n 2)]
  apply add_le_add
  · refine le_trans (mul_le_of_le_one_right (pow_nonneg hb.le _) hz) ?_
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm _ (4 : ℝ)]
    exact hw
  refine le_trans (mul_le_mul_of_nonneg_left hm (bin_pos hb ha (by omega : 1 ≤ n)).le) ?_
  rw [bin_odds hb a (by omega : 1 ≤ n), Nat.choose_one_right, pow_one,
    ← mul_div_assoc (bin b a n 2), le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hw hq.le using 1 <;> ring

private theorem factorial_tail (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) (1/2)) (n : ℕ) :
    (∑ k ∈ range n, d^(k+1) / (↑(k+3).factorial : ℝ)) ≤ d/3 := by
  have hgeom : (∑ k ∈ range n, d^(k+1)) ≤ 2*d := by
    induction n with
    | zero => simpa using (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd.1)
    | succ n ih =>
      rw [sum_range_succ']
      have hs (k : ℕ) : d^(k+1+1) = d^(k+1)*d := pow_succ _ _
      simp only [hs, ← sum_mul, zero_add, pow_one]
      nlinarith [mul_le_mul_of_nonneg_right ih hd.1, mul_le_mul_of_nonneg_left hd.2 hd.1]
  calc
    _ ≤ ∑ k ∈ range n, d^(k+1) / 6 := by
      refine sum_le_sum fun k _ => div_le_div_of_nonneg_left (pow_nonneg hd.1 _) (by norm_num) ?_
      exact_mod_cast (show 6 ≤ (k+3).factorial from Nat.factorial_le (by omega : 3 ≤ k+3))
    _ ≤ _ := by rw [← sum_div]; linarith

/-- Nonnegative contribution of all terms outside the two-word event.
The parameter n remains explicit, including the case n = 2 with empty upper tail. -/
theorem off_pair_bounds (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (hd : ((n : ℝ)*a/b) / q^2 ≤ 1/2)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) {m : ℕ → ℝ}
    (hm : ∀ l, 0 ≤ m (l+1)) (hm1 : m 1 ≤ q)
    (hm2 : ∀ k, m (k+2) ≤ (1/2) * (1/q^2)^k) :
    let r := (n : ℝ)*a/b
    let total := b^n * z + ∑ k ∈ range n, bin b a n (k+1) * m (k+1)
    total - bin b a n 2 * m 2 ∈ Set.Icc (0 : ℝ)
      (bin b a n 2 * ((4/r^2 + 4*q/r) + (r / q^2)/3)) := by
  intro r total
  let d := r/q^2
  have hdn : 0 ≤ d := by unfold d r; positivity
  let f (k : ℕ) := bin b a n (k+1) * m (k+1)
  have he : total - bin b a n 2 * m 2 =
      b^n * z + f 0 + ∑ k ∈ range (n-2), f (k+2) := by
    have hsplit : (∑ k ∈ range n, f k) = ((∑ k ∈ range (n-2), f (k+2)) + f 1) + f 0 := by
      conv_lhs => rw [show n = n-2+1+1 by omega, sum_range_succ', sum_range_succ']
    change b^n * z + (∑ k ∈ range n, f k) - f 1 = _
    rw [hsplit]
    ring
  rw [he]
  have hf (k : ℕ) (hk : k < n) : 0 ≤ f k :=
    mul_nonneg (bin_pos hb ha hk).le (hm k)
  refine ⟨add_nonneg (add_nonneg (mul_nonneg (pow_nonneg hb.le _) hz.1)
    (hf 0 (by omega))) (sum_nonneg fun k hk => hf _ (by have := mem_range.mp hk; omega)), ?_⟩
  rw [mul_add (bin b a n 2)]
  refine add_le_add (low_terms hn hb ha hq hz.2 hm1) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (factorial_tail d ⟨hdn,hd⟩ (n-2))
    (bin_pos hb ha hn).le)
  rw [Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' : k+1+2 ≤ n := by have := mem_range.mp hk; omega
  refine (mul_le_mul (bin_ratio hb ha hk') (hm2 (k+1)) (hm (k+2))
    (le_trans (bin_pos hb ha hk').le (bin_ratio hb ha hk'))).trans_eq ?_
  unfold d r
  rw [div_eq_mul_one_div _ (q^2), mul_pow]
  ring

end
end MinimaxTesting.Mask
