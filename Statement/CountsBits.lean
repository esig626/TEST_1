import Statement
import Statement.CountsPool
import Statement.SamplingBits

/-! One upper bound for every integer total in a single word draw. -/
set_option autoImplicit false
namespace MinimaxTesting.Counts
open Prefix (width)

def bitBound (s J M n d : ℕ) : ℕ :=
  1 + (s + 2 + width (d+2)*M)*n + width (J+1)*(n*d) + width M*(n+2)

private theorem width_le (m : ℕ) : m ≤ 2^width m := by
  exact_mod_cast (Prefix.width_bounds m).1

theorem denom_le (s M d : ℕ) :
    denom s ((d+2)^M) ≤ 2^(s + 2 + width (d+2)*M) := by
  let k := s + width (d+2)*M
  have h1 : 2^s ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have h2 : (d+2)^M ≤ 2^k := by
    refine le_trans (Nat.pow_le_pow_left (width_le (d+2)) M) ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  rw [show s + 2 + width (d+2)*M = k + 2 by unfold k; omega, pow_add]
  unfold denom
  omega

theorem bits (s J d : ℕ) {M n : ℕ} (hm : 0 < M) (hn : 0 < n) :
    let D := denom s ((d+2)^M)
    let W := terminalDenom D J n d
    let B := 2^bitBound s J M n d
    D ≤ B ∧ (∀ m ≤ n, D^m ≤ B) ∧ W*M^n ≤ B ∧ 2*W*M^(n+2) ≤ B := by
  intro D W B
  have h1 : D^n ≤ 2^((s+2+width (d+2)*M)*n) := by
    rw [pow_mul 2]
    exact Nat.pow_le_pow_left (denom_le s M d) _
  have h2 : (J+1)^(n*d) ≤ 2^(width (J+1)*(n*d)) := by
    rw [pow_mul 2]
    exact Nat.pow_le_pow_left (width_le _) _
  have h3 : M^(n+2) ≤ 2^(width M*(n+2)) := by
    rw [pow_mul 2]
    exact Nat.pow_le_pow_left (width_le _) _
  have h4 : 2*W*M^(n+2) ≤ B := by
    change 2 * (D^n * (J+1)^(n*d)) * M^(n+2) ≤ 2^bitBound s J M n d
    rw [bitBound,pow_add 2,pow_add 2,pow_add 2,pow_one,← mul_assoc 2]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2) h3
  have h5 : W*M^n ≤ B := by
    refine le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hm (Nat.le_add_right _ 2))) h4
    omega
  have h6 : D^n ≤ B := by
    have hj : 1 ≤ (J+1)^(n*d) := by exact Nat.one_le_pow _ _ (by omega)
    have hm' : 1 ≤ M^n := Nat.one_le_pow _ _ hm
    exact le_trans (Nat.le_mul_of_pos_right _ hj) ((Nat.le_mul_of_pos_right W hm').trans h5)
  have hp : 0 < D := denom_pos _ _
  exact ⟨(Nat.le_self_pow hn.ne' D).trans h6,
    fun _ h => (Nat.pow_le_pow_right hp h).trans h6, h5, h4⟩

end MinimaxTesting.Counts
