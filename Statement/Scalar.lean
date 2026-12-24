module

public import Statement.Exact
public import Mathlib.Analysis.Analytic.Binomial

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MinimaxTesting.Exact
noncomputable section

def binCoeff (a : Order) (k : ℕ) : ℝ := Ring.multichoose (a.val - 1) k

/-- The scalar identity includes the endpoint at which the denominator vanishes. -/
theorem scalar_series (a : Order) :
    (∀ k, 0 ≤ binCoeff a k) ∧ (a.val = 2 → ∀ k, binCoeff a k = 1) ∧
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (∑' k : ℕ, ENNReal.ofReal (binCoeff a k * (1 - y) ^ k)) =
        ENNReal.ofReal y ^ (1 - a.val) := by
  have ha : 1 < a.val := a.property
  have hp : 0 < a.val - 1 := sub_pos.mpr ha
  have hb : ∀ k, 0 ≤ binCoeff a k := by
    intro k
    have h : 0 ≤ (ascPochhammer ℝ k).eval (a.val - 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval]
        exact mul_nonneg ih (add_nonneg hp.le (Nat.cast_nonneg _))
    rw [← Polynomial.ascPochhammer_smeval_eq_eval,
      ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h (by exact_mod_cast Nat.factorial_pos k)
  refine ⟨hb, ?_, ?_⟩
  · intro h k
    rw [binCoeff, h, show (2 : ℝ) - 1 = 1 by norm_num, Ring.multichoose_one]
  have interior (y : ℝ) (hy : 0 < y) (h1 : y ≤ 1) :
      (∑' k : ℕ, ENNReal.ofReal (binCoeff a k * (1 - y) ^ k)) =
        ENNReal.ofReal y ^ (1 - a.val) := by
    have hm : 1 - y ∈ Metric.eball (0 : ℝ) 1 := by
      have h : |1 - y| < 1 := by rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
      simpa [eNorm_eq_nnNorm] using! h
    have hs : HasSum (fun k => binCoeff a k * (1 - y) ^ k) (1 / y ^ (a.val - 1)) := by
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
        sub_sub_cancel, binCoeff, Ring.multichoose_eq] using
        (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (a.val - 1)).hasSum hm
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k =>
      mul_nonneg (hb k) (pow_nonneg (sub_nonneg.mpr h1) k)) hs.summable, hs.tsum_eq,
      ENNReal.ofReal_rpow_of_pos hy, ← neg_sub a.val 1, Real.rpow_neg hy.le, one_div]
  intro y hy h1
  rcases hy.eq_or_lt with h | h
  · subst y
    refine le_antisymm ?_ ?_
    · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (sub_neg.mpr ha)]
      exact le_top
    have ht : Tendsto (fun x : ℝ => ENNReal.ofReal x ^ (1 - a.val)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal 0 ^ (1 - a.val))) :=
      (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).continuousWithinAt
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with x hx hx'
    have xpos : 0 < x := hx
    have x1 : x ≤ 1 := hx'
    rw [← interior x xpos x1]
    apply tsum_le_tsum
    intro k
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr x1) (sub_le_sub_left xpos.le _) k) (hb k))
  · exact interior y h h1

end
end MinimaxTesting.Exact
end
