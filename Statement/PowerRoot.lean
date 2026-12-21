import Statement
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith

/-! Increasing polynomial approximations to the nonnegative real pth root on the unit interval. -/

set_option autoImplicit false
open Filter Topology Polynomial

namespace MinimaxTesting.Power

noncomputable section

/-- An explicit sequence, with rational coefficients, for every positive integer p. -/
def rootPoly (p : ℕ) : ℕ → Polynomial ℝ
  | 0 => 0
  | k + 1 => let P := rootPoly p k
             P + (X - P ^ p) * C (p : ℝ)⁻¹

theorem rootPoly_step (p k : ℕ) (z : ℝ) :
    (rootPoly p (k+1)).eval z =
      (rootPoly p k).eval z + (z - (rootPoly p k).eval z ^ p) / p := by
  simp [rootPoly, div_eq_mul_inv]

variable {p : ℕ} (hp : 0 < p) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)

include hp hz in
theorem rootPoly_bounds (k : ℕ) :
    0 ≤ (rootPoly p k).eval z ∧ (rootPoly p k).eval z ≤ z ^ (p : ℝ)⁻¹ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let r := z ^ (p : ℝ)⁻¹
  have hr : 0 ≤ r := Real.rpow_nonneg hz.1 _
  have hr' : r ≤ 1 := Real.rpow_le_one hz.1 hz.2 (inv_nonneg.mpr hp'.le)
  have he : r ^ p = z := Real.rpow_inv_natCast_pow hz.1 hp.ne'
  induction k with
  | zero => simpa [rootPoly] using hr
  | succ k ih =>
    let x := (rootPoly p k).eval z
    have hpow : x ^ p ≤ z := (pow_le_pow_left₀ ih.1 ih.2 p).trans_eq he
    have hdiff : z - x ^ p ≤ (r - x) * p := by
      have ha := abs_pow_sub_pow_le r x p
      rw [he, abs_of_nonneg (sub_nonneg.mpr hpow), abs_of_nonneg (sub_nonneg.mpr ih.2),
        abs_of_nonneg hr, abs_of_nonneg ih.1, max_eq_left ih.2] at ha
      exact ha.trans (mul_le_of_le_one_right
        (mul_nonneg (sub_nonneg.mpr ih.2) hp'.le) (pow_le_one₀ hr hr'))
    rw [rootPoly_step]
    exact ⟨add_nonneg ih.1 (div_nonneg (sub_nonneg.mpr hpow) hp'.le),
      by change x + (z - x ^ p) / p ≤ r; linarith [(div_le_iff₀ hp').mpr hdiff]⟩

include hp hz in
theorem rootPoly_tendsto :
    Tendsto (fun k => (rootPoly p k).eval z) atTop (𝓝 (z ^ (p : ℝ)⁻¹)) := by
  let f (k : ℕ) := (rootPoly p k).eval z
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hm : Monotone f := by
    refine monotone_nat_of_le_succ fun k => ?_
    obtain ⟨hl, hu⟩ := rootPoly_bounds hp hz k
    have hpow := pow_le_pow_left₀ hl hu p
    rw [Real.rpow_inv_natCast_pow hz.1 hp.ne'] at hpow
    unfold f
    rw [rootPoly_step]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hpow) hp'.le)
  have hb : BddAbove (Set.range f) := by
    refine ⟨z ^ (p : ℝ)⁻¹, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (rootPoly_bounds hp hz k).2
  let r := ⨆ k, f k
  have hr : 0 ≤ r := (rootPoly_bounds hp hz 0).1.trans (le_ciSup hb 0)
  have ht : Tendsto f atTop (𝓝 r) := tendsto_atTop_ciSup hm hb
  have ht' : Tendsto (fun k => f (k+1)) atTop (𝓝 r) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hx : Tendsto (fun k => f (k+1)) atTop (𝓝 (r + (z - r ^ p) / p)) := by
    have t := ht.add ((tendsto_const_nhds (x := z) |>.sub (ht.pow p)).div_const (p : ℝ))
    exact t.congr (fun k => (rootPoly_step p k z).symm)
  have hfix := tendsto_nhds_unique ht' hx
  have hzero : (z - r ^ p) / (p : ℝ) = 0 := by linarith
  have hpow : z = r ^ p := sub_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hp'.ne')
  have hroot : z ^ (p : ℝ)⁻¹ = r := by rw [hpow, Real.pow_rpow_inv_natCast hr hp.ne']
  rw [hroot]
  exact ht

end
end MinimaxTesting.Power
