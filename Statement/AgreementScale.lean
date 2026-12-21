import Statement
import Statement.AgreementBudget
import Statement.RatePaths
import Mathlib.NumberTheory.Bertrand

/-! Integer parameter choices for every sufficiently large label count. -/

set_option autoImplicit false
open Filter
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

/-- Find a prime between consecutive powers at the scale of the eighth root. -/
theorem prime_scale {L M : ℕ} (hL : 2 ≤ L) (hM : (2*L)^8 ≤ M) :
    ∃ q, Nat.Prime q ∧ L ≤ q ∧ q^8 ≤ M ∧ M ≤ q^16 := by
  have he : ∃ j : ℕ, M < (2*j)^8 :=
    ⟨M+1, lt_of_lt_of_le (show M < 2*(M+1) by omega) (Nat.le_self_pow (by decide) _)⟩
  let j := Nat.find he
  have hj : M < (2*j)^8 := Nat.find_spec he
  have hlj : L < j := by
    by_contra! h
    exact (not_le.mpr hj) ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 8).trans hM)
  have hmin : (2 * (j-1))^8 ≤ M :=
    le_of_not_gt (Nat.find_min he (show j-1 < j by omega))
  obtain ⟨q, hq, hqj, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (j-1) (by omega)
  refine ⟨q, hq, by omega, (Nat.pow_le_pow_left hu 8).trans hmin, ?_⟩
  have hl : 2*j ≤ q^2 := by
    have h2 : 2 ≤ q := by omega
    have hjq : j ≤ q := by omega
    nlinarith
  exact hj.le.trans ((Nat.pow_le_pow_left hl 8).trans_eq (by ring))

/-- A convenient alphabet size threshold for a budget of degree a. -/
def fieldFloor (a : ℕ) : ℕ :=
  alphabetFloor (2*a) + 1281 * (16*(2*a)+1).factorial + 2

theorem scale_budget {a q M k : ℕ} (ha : 1 ≤ a) (hq : fieldFloor a ≤ q)
    (hlo : q^8 ≤ M) (hhi : M ≤ q^16) (hk : k ≤ M^a) :
    let t := 16*(2*a)+1
    2 ≤ t ∧ 4*t^2 ≤ q ∧ 4*q^6 ≤ M ∧ 512*t.factorial ≤ q ∧
    1280*q^2*t.factorial < M ∧
    2 * (k + q^4 + 1)^2 * (48*t.factorial)^3 ≤ q^t := by
  intro t
  change alphabetFloor (2*a) + 1281 * t.factorial + 2 ≤ q at hq
  obtain ⟨ht, hs, hroom, _, hc⟩ :=
    polynomial_budget (show 1 ≤ 2*a by omega) (show alphabetFloor (2*a) ≤ q by omega)
  have hp : 0 < q := by omega
  refine ⟨ht, hs, hroom.trans hlo, by omega, ?_, ?_⟩
  · calc
      _ = 1280 * t.factorial * q^2 := by ring
      _ < q * q^2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp _)
      _ = q^3 := by ring
      _ ≤ q^8 := Nat.pow_le_pow_right hp (by decide)
      _ ≤ M := hlo
  · have hka : k ≤ (q^8)^(2*a) :=
      hk.trans ((Nat.pow_le_pow_left hhi a).trans_eq (by ring))
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show k + q^4 + 1 ≤ (q^8)^(2*a) + q^4 + 1 by omega) 2))) hc

/-- On either ceiling path, any fixed polynomial degree in n+M is absorbed by
a degree depending only on it in the number of labels. -/
theorem path_budget (a : ℕ) (b : Bool) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n in atTop, (n + Realization.size b γ n)^a ≤ (Realization.size b γ n)^(3*a) := by
  have ht := Realization.size_tendsto hγ b
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop ⌈γ⁻¹⌉₊)] with n h2 hbound
  let M := Realization.size b γ n
  have hinv : γ⁻¹ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hbound)
  have hlin : (n:ℝ) * γ ≤ M := by
    unfold M Realization.size
    cases b
    · exact Nat.le_ceil _
    · exact (le_trans (by linarith : (n:ℝ)*γ ≤ (n:ℝ)*γ+1)
        (Real.add_one_le_exp _)).trans (Nat.le_ceil _)
  have hn : n ≤ M^2 := by
    have hr : (n:ℝ) ≤ (M:ℝ)^2 := by
      calc
        _ = ((n:ℝ)*γ) * γ⁻¹ := by field_simp
        _ ≤ (M:ℝ) * (M:ℝ) := mul_le_mul hlin hinv (by positivity) (by positivity)
        _ = _ := (pow_two _).symm
    exact_mod_cast hr
  change 2 ≤ M at h2
  have hu : n + M ≤ M^3 := by
    have hsq : M ≤ M^2 := Nat.le_self_pow (by decide) _
    have hh := Nat.mul_le_mul_right (M^2) h2
    nlinarith
  rw [pow_mul]
  exact Nat.pow_le_pow_left hu a

end
end MinimaxTesting.Agreement
