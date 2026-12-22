import Statement.Theorem4.Target
import Mathlib.Data.Nat.Choose.Cast

/-! Probability margins for the two rare groups in the indistinguishable pairs. -/
set_option autoImplicit false

namespace MinimaxTesting.Theorem4.Margins

private theorem two_lower {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    1 - (n * p)^3 / 6 ≤ (1-p)^n + n * p * (1-p)^(n-1) +
      n.choose 2 * p^2 * (1-p)^(n-2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step :
        (1-p)^(n+1) + ((n+1 : ℕ) : ℝ) * p * (1-p)^n +
          (n+1).choose 2 * p^2 * (1-p)^((n+1)-2) =
        (1-p)^n + n * p * (1-p)^(n-1) + n.choose 2 * p^2 * (1-p)^(n-2) -
          n.choose 2 * p^3 * (1-p)^(n-2) := by
      simp only [Nat.cast_choose_two]
      match n with
      | 0 => norm_num
      | 1 => norm_num; ring
      | k+2 =>
        rw [show k+2+1-2 = k+1 by omega, show k+2-2=k by omega, show k+2-1=k+1 by omega]
        push_cast
        simp only [pow_succ]
        ring
    have hn : (0 : ℝ) ≤ n := by positivity
    have hc : (n.choose 2 : ℝ) ≤ (n : ℝ)^2 / 2 := by
      rw [Nat.cast_choose_two]
      linarith
    have hd := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := n-2) (sub_nonneg.mpr hp') (sub_le_self 1 hp))
      (show (0 : ℝ) ≤ n.choose 2 * p^3 by positivity)
    have hb := mul_le_mul_of_nonneg_right hc (pow_nonneg hp 3)
    rw [Nat.succ_sub_one, step, Nat.cast_succ]
    linarith only [ih, hd, hb, mul_nonneg hn (pow_nonneg hp 3), pow_nonneg hp 3]

/-- Count the three ordered principal sign patterns which succeed in the high row.
Three ordered patterns fail in the low row. Each has the same mass lower bound. -/
theorem separation {n : ℕ} (hn : 100 ≤ n) {β : ℝ} (hβ : β = 1 - 1 / (5 * n : ℝ)) :
    0.992 < β^n + n * (1-β) * β^(n-1) +
        n.choose 2 * 3 * (0.999 / (10 * n : ℝ))^2 * β^(n-2) ∧
    0.011 < n.choose 2 * 3 * (0.999 / (10 * n : ℝ))^2 * β^(n-2) := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let p : ℝ := 1 / (5 * n : ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    unfold p
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * n)]
    linarith
  have he : (n : ℝ) * p = 1/5 := by unfold p; field_simp
  have hb : β = 1-p := hβ
  have hm : n.choose 2 * (p : ℝ)^2 = (1-(1 : ℝ)/n)/50 := by
    rw [Nat.cast_choose_two]
    unfold p
    field_simp
    ring
  have hlow : 0.0198 ≤ n.choose 2 * p^2 := by
    rw [hm]
    have hi : (1 : ℝ) / n ≤ 0.01 := (div_le_iff₀ hn0).mpr (by linarith)
    linarith
  have hupp : n.choose 2 * p^2 ≤ 0.02 := by
    rw [hm]
    linarith [show (0 : ℝ) ≤ 1 / n by positivity]
  have hbl : (0.8 : ℝ) ≤ β^(n-2) := by
    have hm' := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le n 2)) hp
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) (n-2)
    rw [← sub_eq_add_neg, ← hb] at h
    linarith only [h, he, hm']
  have hbu : β^(n-2) ≤ (1 : ℝ) := by
    rw [hb]
    exact pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self _ hp)
  have hlo := mul_le_mul hlow hbl (by norm_num) (by positivity)
  have hhi := mul_le_mul hupp hbu (by linarith) (by norm_num)
  have ha := two_lower hp hp' n
  rw [he, ← hb] at ha
  have hs : 0.999 / (10 * n : ℝ) = 0.999 * p / 2 := by
    unfold p
    field_simp
    ring
  rw [hs, show 1 - β = p by linarith only [hb]]
  constructor
  · rw [he]
    linarith only [ha, hhi]
  · linarith only [hlo]

end MinimaxTesting.Theorem4.Margins
