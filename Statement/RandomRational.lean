import Statement
import Statement.RandomLookup

/-! Clear denominators of finite nonnegative rational weights. This construction
can require enumeration. A precomputed common scale can be supplied instead. -/
set_option autoImplicit false
namespace MinimaxTesting.Random
open Finset

variable {C : ℕ}

def accumulated (w : Fin C → ℕ) (j : ℕ) :=
  ∑ k ∈ range j, if h : k < C then w ⟨k,h⟩ else 0

theorem accumulated_spec (w : Fin C → ℕ) : IsPrefix w (accumulated w) := by
  refine ⟨by simp [accumulated], ?_⟩
  intro i
  simp [accumulated, sum_range_succ, i.isLt]

def integerWeights (a : Fin C → ℚ≥0) (D : ℕ) (i : Fin C) :=
  (a i).num * (D / (a i).den)

theorem common_scale (a : Fin C → ℚ≥0) :
    0 < ∏ i, (a i).den ∧ ∀ i, (a i).den ∣ ∏ j, (a j).den :=
  ⟨prod_pos fun i _ => (a i).den_pos, fun i => dvd_prod_of_mem (fun j => (a j).den) (mem_univ i)⟩

theorem rational (a : Fin C → ℚ≥0) (ha : 0 < ∑ i, (a i : ℝ))
    {D : ℕ} (hD : 0 < D) (hd : ∀ i, (a i).den ∣ D) :
    let w := integerWeights a D
    let p := accumulated w
    IsPrefix w p ∧ 0 < p C ∧ ∀ i, (w i : ℝ) / p C = (a i : ℝ) / ∑ j, (a j : ℝ) := by
  have hw (i : Fin C) : (integerWeights a D i : ℝ) = D * (a i : ℝ) := by
    have hne : ((a i).den : ℝ) ≠ 0 := by exact_mod_cast (a i).den_ne_zero
    rw [integerWeights, Nat.cast_mul, NNRat.cast_def, ← mul_div_assoc, eq_div_iff hne,
      mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel (hd i), mul_comm]
  have hp := accumulated_spec (integerWeights a D)
  have he : (accumulated (integerWeights a D) C : ℝ) = D * ∑ j, (a j : ℝ) := by
    rw [hp.total, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun i _ => hw i
  refine ⟨hp, ?_, fun i => ?_⟩
  · have e : 0 < (accumulated (integerWeights a D) C : ℝ) := he.symm ▸ (by positivity :
      0 < (D : ℝ) * ∑ j, (a j : ℝ))
    exact_mod_cast e
  · rw [hw i, he, mul_div_mul_left _ _ (by positivity)]

end MinimaxTesting.Random
