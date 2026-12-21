import Statement
import Statement.PairSampler
import Statement.GainRound
import Statement.GridBudget

/-! Budgets for the one-observation queries and the geometric grid. -/
set_option autoImplicit false
namespace MinimaxTesting.Prefix
noncomputable section

def width (m : ℕ) := m.log2+1

theorem width_bounds (m : ℕ) : (m:ℝ) ≤ 2^width m ∧ width m ≤ m+1 := by
  refine ⟨?_, Nat.succ_le_succ (Nat.log2_le_self m)⟩
  have h : m < 2 ^ width m := by
    by_cases hm : m = 0
    · subst m; positivity
    by_contra! hx
    exact Nat.not_succ_le_self _ ((Nat.le_log2 hm).mpr hx)
  exact_mod_cast h.le

def levelBits (n M b Q : ℕ) := width Q + width M * (n+2) + b*n

def answerBits (n M b Q d : ℕ) :=
  width (6*n) + width (d+2)*M + levelBits n M b Q

theorem scale_bits {k : ℕ} {a : ℝ} (ha : a ≤ 2^k) (m : ℕ) :
    a * (1/2:ℝ)^(k+m) ≤ (1/2:ℝ)^m := by
  apply (mul_le_mul_of_nonneg_right ha (show (0:ℝ) ≤ (1/2:ℝ)^(k+m) by positivity)).trans
  rw [pow_add, ← mul_assoc, ← mul_pow, show (2:ℝ)*(1/2) = 1 by norm_num,
    one_pow, one_mul]

theorem level_bits {n M b Q : ℕ} (hQ : 0 < Q) {A : ℝ}
    (ha : (1/2:ℝ)^(b*n) ≤ A) :
    (M:ℝ)^(n+2) * (1/2:ℝ)^levelBits n M b Q ≤ (1 / (Q:ℝ))*A := by
  have h : (Q:ℝ) * (M:ℝ)^(n+2) ≤ (2:ℝ)^(width Q + width M * (n+2)) := by
    rw [pow_add (2:ℝ), pow_mul (2:ℝ)]
    exact mul_le_mul (width_bounds Q).1 (pow_le_pow_left₀ (by positivity) (width_bounds M).1 _)
      (by positivity) (by positivity)
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  rw [one_div (Q:ℝ), le_inv_mul_iff₀ hq, ← mul_assoc]
  exact (scale_bits h (b*n)).trans ha

theorem answer_bits {n M b Q d : ℕ} (hQ : 0 < Q) {A : ℝ}
    (ha : (1/2:ℝ)^(b*n) ≤ A) :
    prefixRadius n M d ((1/2:ℝ)^answerBits n M b Q d) ≤ (1 / (Q:ℝ))*A := by
  have h : (6*n : ℝ) * ((d+2)^M : ℕ) ≤ (2:ℝ)^(width (6*n) + width (d+2)*M) := by
    rw [pow_add,pow_mul,Nat.cast_pow]
    have hn := (width_bounds (6*n)).1
    push_cast at hn
    exact mul_le_mul hn (pow_le_pow_left₀ (by positivity) (width_bounds _).1 _)
      (by positivity) (by positivity)
  apply le_trans _ (level_bits (M := M) hQ ha)
  apply le_trans _ (mul_le_mul_of_nonneg_left (scale_bits h (levelBits n M b Q))
    (show (0:ℝ) ≤ (M:ℝ)^(n+2) by positivity))
  unfold prefixRadius answerBits
  exact le_of_eq (by ring)

theorem grid_bits {n M b Q : ℕ} (hn : 0 < n) (hQ : 0 < Q) {A : ℝ}
    (ha : (1/2:ℝ)^(b*n) ≤ A) :
    let J := n*Q
    let β := Power.ratio J
    let d := J * levelBits n M b Q
    β ∈ Set.Icc (0:ℝ) 1 ∧ 1 - 1/(Q:ℝ) ≤ β^n ∧
      (M:ℝ)^2 * (β^d * (M:ℝ)^n) ≤ (1 / (Q:ℝ))*A := by
  have ht := Power.grid_budget (Nat.mul_pos hn hQ) n (levelBits n M b Q)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨ht.1, ?_, ?_⟩
  · rw [Nat.cast_mul, show (n:ℝ) / (n * (Q:ℝ)) = 1 / (Q:ℝ) by field_simp] at ht
    exact ht.2.1
  · refine le_trans ?_ (level_bits (M := M) hQ ha)
    rw [pow_add, mul_comm ((M:ℝ)^n)]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left ht.2.2 (by positivity))

end
end MinimaxTesting.Prefix
