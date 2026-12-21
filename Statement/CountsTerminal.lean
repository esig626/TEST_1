import Statement
import Statement.CountsTable
import Statement.GridBudget

/-! Clear the common denominator of all endpoint weights. -/
set_option autoImplicit false
namespace MinimaxTesting.Counts
open MinimaxTesting.Convolution
noncomputable section

variable {C d D J : ℕ} {p : Bin d → ℝ}

def terminalDenom (D J n d : ℕ) : ℕ := D^n * (J+1)^(n*d)

theorem terminalDenom_pos (hD : 0 < D) (J n d : ℕ) : 0 < terminalDenom D J n d := by
  unfold terminalDenom
  positivity

theorem ratio_eq (hJ : 0 < J) : Power.ratio J = (J:ℝ) / (J+1) := by
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  rw [Power.ratio]
  field_simp

theorem power_eq (hJ : 0 < J) {a b : ℕ} (ha : a ≤ b) :
    ((J^a * (J+1)^(b-a) : ℕ) : ℝ) = ((J+1 : ℕ) : ℝ)^b * Power.ratio J ^ a := by
  rw [ratio_eq hJ, div_pow]
  push_cast
  conv_rhs => lhs; rw [← Nat.sub_add_cancel ha, pow_add]
  rw [mul_assoc, mul_div_cancel₀ _ (by positivity), mul_comm]

theorem tilt_scaled (hJ : 0 < J) (M n : ℕ) {s : State} (hs : s ∈ box d n) :
    Scaled ((J+1)^(n*d)) (tilt (Power.ratio J) M n s) := by
  have he : ∀ a ≤ n*d, Scaled ((J+1)^(n*d)) (Power.ratio J ^ a) := by
    intro a ha
    exact ⟨J^a * (J+1)^(n*d-a), by rw [Nat.cast_pow (J+1)]; exact power_eq hJ ha⟩
  rw [mem_box] at hs
  have hm : Scaled 1 ((M:ℝ)^n) := ⟨M^n, by simp⟩
  have ht : Scaled ((J+1)^(n*d)) (min (Power.ratio J^s.1) (Power.ratio J^s.2)) := by
    rcases le_total (Power.ratio J^s.1) (Power.ratio J^s.2) with h | h
    · rw [min_eq_left h]
      exact he _ hs.1
    · rw [min_eq_right h]
      exact he _ hs.2
  simpa only [tilt,one_mul] using hm.mul ht

theorem terminal_scaled (hp : ∀ k, Scaled D (p k)) (hJ : 0 < J)
    (M n : ℕ) (s : State) :
    Scaled (terminalDenom D J n d) (terminal p (Power.ratio J) M n s) := by
  by_cases hs : s ∈ box d n
  · exact (table_scaled hp n s).mul (tilt_scaled hJ M n hs)
  · rw [terminal, outside _ _ _ hs, zero_mul]
    exact Scaled.zero _

theorem total_scaled (hp : ∀ k, Scaled D (p k)) (hJ : 0 < J) (M n : ℕ) :
    Scaled (terminalDenom D J n d) (total p (Power.ratio J) M n) :=
  Scaled.sum _ (terminal_scaled hp hJ M n)

theorem total_le (w : Weights C) (c : Fin C → Option (Bin d)) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (M n : ℕ) :
    total (grouped w c) β M n ≤ (M:ℝ)^n := by
  have h (s : State) : tilt β M n s ≤ (M:ℝ)^n :=
    mul_le_of_le_one_right (by positivity)
      ((min_le_left _ _).trans (pow_le_one₀ hβ.1 hβ.2))
  calc
    _ ≤ ∑ s ∈ box d n, table (grouped w c) n s * (M:ℝ)^n :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (h i) (table_nonneg (grouped_nonneg w c) n i)
    _ ≤ (M:ℝ)^n := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) (sum_table_le_one w c n)

end
end MinimaxTesting.Counts
