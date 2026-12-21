import Statement
import Statement.WorkProgram
import Statement.OutputCell

/-! Evaluate the final score using an integer numerator, truncated
subtraction and an explicit denominator. No root approximations are needed. -/
set_option autoImplicit false
namespace MinimaxTesting.Work
open scoped Classical
open Tapes
variable {M : ℕ}

def payout (T W N Q : ℕ) (u : Register M) : ℕ × ℕ :=
  (T * (Q * u.num - 44 * N * u.den), 2 * W * N * Q * u.den)

noncomputable def fraction (r : ℕ × ℕ) : ℝ := (r.1:ℝ) / r.2

theorem payout_value (T W N Q : ℕ) (hw : 0 < W) (hn : 0 < N) (hq : 0 < Q)
    (u : Register M) :
    fraction (payout T W N Q u) =
      Cap.corrected ((T:ℝ)/(2*W)) (1/(Q:ℝ)) N (value u) := by
  unfold fraction payout Cap.corrected value
  dsimp only
  by_cases hd : u.den = 0
  · simp only [hd,mul_zero,Nat.cast_zero,div_zero,zero_div,sub_eq_add_neg]
    rw [zero_add, max_eq_left (neg_nonpos.mpr (by positivity))]
  have hp := Nat.pos_of_ne_zero hd
  have h : (T:ℝ)/(2*W) * (u.num/u.den/N) - 2 * (22 * (1/(Q:ℝ))) * ((T:ℝ)/(2*W)) =
      ((T:ℝ) * (Q * (u.num:ℝ) - 44 * N * (u.den:ℝ))) / (2 * W * N * Q * (u.den:ℝ)) := by
    field_simp
    ring
  rw [h]
  by_cases he : 44 * N * u.den ≤ Q * u.num
  · have hl : (44:ℝ) * N * u.den ≤ (Q:ℝ) * u.num := by exact_mod_cast he
    rw [Nat.cast_mul,Nat.cast_sub he]
    push_cast
    exact (max_eq_right (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hl))
      (by positivity))).symm
  · have hl : (Q:ℝ) * u.num ≤ 44 * N * (u.den:ℝ) := by exact_mod_cast (le_of_not_ge he)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),mul_zero,Nat.cast_zero,zero_div]
    exact (max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl)) (by positivity))).symm

theorem probability {σ : Type} [Fintype σ] (r : σ → Result (Register M))
    {q : ℕ} {F : (ℝ → ℝ) → ℝ} (hr : Runs (observe value r) q F) (ok : ℝ → Prop) :
    let valid := fun x => Cap.valid ok ((r x).1.map value)
    ((Finset.univ.filter fun x => valid x).card:ℝ) / Fintype.card σ =
      F (fun z => if ok z then 1 else 0) := by
  intro valid
  let f := fun z => if ok z then (1:ℝ) else 0
  rw [← hr.2 f,mean,← Finset.sum_boole]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [valid,observe]
  split_ifs with hx <;> cases hh : (r x).1 <;> simp_all only [Option.map_none, Option.map_some, Cap.valid, reward, f, ite_true, ite_false, not_false_eq_true]

end MinimaxTesting.Work
