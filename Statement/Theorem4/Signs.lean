import Statement.Theorem4.Target

/-! Closed threshold comparisons in the two rare groups of the hard law. -/
set_option autoImplicit false

namespace MinimaxTesting.Theorem4.Signs
open Real

private theorem bulk_power {n : ℕ} {β : ℝ} (hn : 2 ≤ n)
    (hβ : β = 1 - 1 / (5 * (n : ℝ))) :
    0 < β ∧ β < 1 ∧ β ^ n ≤ 0.9 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hβ₀ : 0 < β := by
    rw [hβ, sub_pos, div_lt_iff₀ (by positivity : (0 : ℝ) < 5 * n)]
    linarith
  refine ⟨hβ₀, hβ.trans_lt (sub_lt_self _ (by positivity)), ?_⟩
  have he : β ≤ exp (-(1 / (5 * (n : ℝ)))) := hβ.trans_le (one_sub_le_exp_neg _)
  have h := pow_le_pow_left₀ hβ₀.le he n
  rw [← exp_natCast_mul, show (n : ℝ) * -(1 / (5 * n)) = -(1 / 5) by
    field_simp, exp_neg] at h
  exact h.trans ((inv_le_iff_one_le_mul₀ (exp_pos _)).mpr
    (by linarith [add_one_le_exp (1 / 5)]))

private theorem one_rare {n : ℕ} {a β b r : ℝ}
    (hn : 2 ≤ n) (ha : 0 < a) (hβ : 0 < β)
    (hp : β ^ n ≤ 0.9) (hb : 0 < b) (hb2 : b ^ 2 = β ^ (n - 2))
    (hr : -0.01 ≤ r) :
    a ^ n ≤ (a / β) ^ (n - 1) * (a * b * exp r) := by
  have her : 0.99 ≤ exp r := by linarith [add_one_le_exp r]
  have hpow : β ^ (n - 1) ≤ b * exp r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul, show (n - 1) * 2 = (n - 2) + n by omega,
      pow_add, mul_pow, hb2]
    exact mul_le_mul_of_nonneg_left
      (hp.trans (by nlinarith only [her] : (0.9 : ℝ) ≤ exp r ^ 2)) (by positivity)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < β ^ (n - 1))]
  calc
    _ ≤ a ^ n * (b * exp r) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      rw [show a ^ n = a ^ (n - 1) * a from
        (congrArg (fun k => a ^ k) (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm).trans
          (pow_succ a (n - 1))]
      ring

private theorem two_rare {n : ℕ} {a β b : ℝ}
    (hn : 2 ≤ n) (hβ : 0 < β) (hb2 : b ^ 2 = β ^ (n - 2)) (s r : ℝ) :
    (a / β) ^ (n - 2) * (a * b * exp s) * (a * b * exp r) =
      a ^ n * exp (s + r) := by
  rw [exp_add, div_pow]
  calc
    _ = a ^ (n - 2) * a ^ 2 * (exp s * exp r) * (b ^ 2 / β ^ (n - 2)) := by ring
    _ = _ := by
      rw [hb2, div_self (by positivity : β ^ (n - 2) ≠ 0), mul_one,
        ← pow_add, Nat.sub_add_cancel hn]

/-- For the ratio at the bulk site use a/β. For the two rare groups use
a·b·exp(t) and a·b·exp(−u). The equal mixed pair belongs to the event.
The two strict upper bounds give failures for the separated pair and
two negative signs, respectively. -/
theorem comparisons {n : ℕ} {a β b : ℝ}
    (hn : 2 ≤ n) (ha : 0 < a) (hβ : β = 1 - 1 / (5 * (n : ℝ)))
    (hb : 0 < b) (hb2 : b ^ 2 = β ^ (n - 2)) :
    0 < β ∧ β ^ n ≤ 0.9 ∧
    a ^ n ≤ (a / β) ^ n ∧
    (∀ r : ℝ, -0.01 ≤ r → a ^ n ≤ (a / β) ^ (n - 1) * (a * b * exp r)) ∧
    (∀ t : ℝ, (a / β) ^ (n - 2) * (a * b * exp t) * (a * b * exp (-t)) = a ^ n) ∧
    (∀ t u : ℝ, t < u →
      (a / β) ^ (n - 2) * (a * b * exp t) * (a * b * exp (-u)) < a ^ n) ∧
    (∀ t u : ℝ, 0 < t → 0 < u →
      (a / β) ^ (n - 2) * (a * b * exp (-t)) * (a * b * exp (-u)) < a ^ n) ∧
    (∀ t u : ℝ, 0 < t → 0 < u →
      a ^ n < (a / β) ^ (n - 2) * (a * b * exp t) * (a * b * exp u)) := by
  obtain ⟨hβ₀, hβ₁, hp⟩ := bulk_power hn hβ
  refine ⟨hβ₀, hp, ?_, fun _ hr => one_rare hn ha hβ₀ hp hb hb2 hr, ?_, ?_, ?_, ?_⟩
  · exact pow_le_pow_left₀ ha.le
      ((le_div_iff₀ hβ₀).mpr (mul_le_of_le_one_right ha.le hβ₁.le)) _
  · intro t
    rw [two_rare hn hβ₀ hb2, add_neg_cancel, exp_zero, mul_one]
  · intro t u htu
    rw [two_rare hn hβ₀ hb2]
    exact mul_lt_of_lt_one_right (by positivity) (exp_lt_one_iff.mpr (by linarith))
  · intro t u ht hu
    rw [two_rare hn hβ₀ hb2]
    exact mul_lt_of_lt_one_right (by positivity) (exp_lt_one_iff.mpr (by linarith))
  · intro t u ht hu
    rw [two_rare hn hβ₀ hb2]
    exact lt_mul_of_one_lt_right (by positivity) (one_lt_exp_iff.mpr (by linarith))

end MinimaxTesting.Theorem4.Signs
