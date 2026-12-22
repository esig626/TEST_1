import Statement.Theorem4.Target

/-! Scalar feasibility of the two-point laws used to constrain the common auxiliary law. -/
set_option autoImplicit false

namespace MinimaxTesting.Theorem4.Guard

/-- Bonferroni bound on the sum of the zero-hit and one-hit probabilities. -/
theorem at_most_one {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    1 - (n * p)^2 / 2 ≤ (1-p)^n + n * p * (1-p)^(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : (1-p)^(n+1) + (↑(n+1 : ℕ) : ℝ) * p * (1-p)^n =
        (1-p)^n + n * p * (1-p)^(n-1) - n * p^2 * (1-p)^(n-1) := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
        ring
    have h := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := n-1) (sub_nonneg.mpr hp') (sub_le_self 1 hp))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg p))
    rw [Nat.succ_sub_one, step, Nat.cast_succ]
    linarith [sq_nonneg p]

private theorem once_lower {p : ℝ} {n : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : n * p ≤ 0.12) : (0.88 : ℝ) ≤ (1-p)^(n-1) := by
  have hm := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le n 1)) hp
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) (n-1)
  rw [← sub_eq_add_neg] at hb
  linarith

/-- Find a leaf probability putting exactly one leaf at the likelihood threshold.
The last inequality certifies that the all-centre outcome also passes. -/
theorem exists_guard {n : ℕ} (hn : 2 ≤ n) {a z y : ℝ}
    (ha : 0 < a) (hz : a ≤ z) (_hy : 0 < y)
    (ht : (n : ℝ) * z^(n-1) * y / a^n ∈ Set.Icc (0.02 : ℝ) 0.105) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ n * p ∈ Set.Icc (0.02 : ℝ) 0.12 ∧
      z^(n-1) * y = a^n * (1-p)^(n-1) * p ∧
      0.992 ≤ (1-p)^n + n * p * (1-p)^(n-1) ∧
      0.011 < n * p * (1-p)^(n-1) ∧
      a^n * (1-p)^n ≤ z^n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let f (p : ℝ) := n * p * (1-p)^(n-1)
  have hc : ContinuousOn f (Set.Icc (0.02 / n) (0.12 / n)) := by
    unfold f
    fun_prop
  have hI : (0.02 : ℝ) / n ≤ 0.12 / n :=
    div_le_div_of_nonneg_right (by norm_num) hn0.le
  have hu : (0.12 : ℝ) / n < 1 := (div_lt_iff₀ hn0).mpr (by linarith)
  have hl : (0 : ℝ) < 0.02 / n := by positivity
  have hfl : f (0.02 / n) ≤ 0.02 := by
    unfold f
    rw [mul_div_cancel₀ _ hn0.ne']
    exact mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (sub_nonneg.mpr (hI.trans hu.le)) (sub_le_self 1 hl.le))
  have hfu : 0.105 ≤ f (0.12 / n) := by
    have he : (n : ℝ) * (0.12 / n) = 0.12 := mul_div_cancel₀ _ hn0.ne'
    have hb := once_lower (hl.le.trans hI) hu.le he.le
    unfold f
    rw [he]
    linarith
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc hI hc
    (show (n : ℝ) * z^(n-1) * y / a^n ∈ Set.Icc (f (0.02/n)) (f (0.12/n)) from
      ⟨hfl.trans ht.1, ht.2.trans hfu⟩)
  have hp0 := hl.trans_le hp.1
  have hp1 := hp.2.trans_lt hu
  have hnp : n * p ∈ Set.Icc (0.02 : ℝ) 0.12 := by
    constructor
    · rw [mul_comm]
      exact (div_le_iff₀ hn0).mp hp.1
    · rw [mul_comm]
      exact (le_div_iff₀ hn0).mp hp.2
  refine ⟨p, hp0, hp1, hnp, ?_, ?_, ?_, ?_⟩
  · unfold f at he
    have hprod := (div_eq_iff (pow_pos ha n).ne').mp he.symm
    apply mul_left_cancel₀ hn0.ne'
    linarith only [hprod]
  · have hs := pow_le_pow_left₀ (mul_nonneg hn0.le hp0.le) hnp.2 2
    linarith only [hs, at_most_one hp0.le hp1.le n]
  · have hb := once_lower hp0.le hp1.le hnp.2
    have hs := mul_le_mul hnp.1 hb (by norm_num) (mul_nonneg hn0.le hp0.le)
    linarith only [hs]
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg ha.le (sub_nonneg.mpr hp1.le))
      ((mul_le_of_le_one_right ha.le (sub_le_self 1 hp0.le)).trans hz) n

end MinimaxTesting.Theorem4.Guard
