import Statement
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive correction for a finite collection of exact linear observations. -/

set_option autoImplicit false
open Finset
open scoped Classical

namespace MinimaxTesting.Correction
noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Extend the discrepancy by a signed vector bounded coordinatewise above by `c U`.
Only the upper bound is used to guarantee positivity of the final distribution. -/
private theorem extend_discrepancy (U D : Ω → ℝ) (T : Finset Ω)
    (H : Submodule ℝ (Ω → ℝ)) (c : ℝ) (hc : 0 ≤ c) (hU : ∀ x, 0 ≤ U x)
    (hr : ∀ h ∈ H, |∑ x ∈ T, (D x - U x) * h x| ≤ c * ∑ x, U x * |h x|) :
    ∃ a : Ω → ℝ, (∀ x, a x ≤ c * U x) ∧
      ∀ h ∈ H, (∑ x, a x * h x) = ∑ x ∈ T, (D x - U x) * h x := by
  let r : H →ₗ[ℝ] ℝ :=
    { toFun h := ∑ x ∈ T, (D x - U x) * h.val x
      map_add' v w := by simp [mul_add, sum_add_distrib]
      map_smul' b v := by simp [mul_sum, mul_left_comm] }
  let N (h : Ω → ℝ) := c * ∑ x, U x * |h x|
  have hom (b : ℝ) (hb : 0 < b) (v : Ω → ℝ) : N (b • v) = b * N v := by
    simp [N, mul_sum, abs_mul, abs_of_pos hb, mul_left_comm]
  have subadd (v w : Ω → ℝ) : N (v + w) ≤ N v + N w := by
    unfold N
    rw [← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hc
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hU x)
  obtain ⟨g, hg, hn⟩ := exists_extension_of_le_sublinear ⟨H, r⟩ N hom subadd
    (fun v => (le_abs_self _).trans (hr v.val v.property))
  let e (x : Ω) : Ω → ℝ := fun y => if x = y then 1 else 0
  refine ⟨fun x => g (e x), ?_, ?_⟩
  · intro x
    simpa [N, e, apply_ite (abs : ℝ → ℝ)] using hn (e x)
  · intro h hh
    calc
      ∑ x, g (e x) * h x = g (∑ x, h x • e x) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = g h := congrArg g (pi_eq_sum_univ h).symm
      _ = _ := hg ⟨h, hh⟩

/-- A measure dominated by two probabilities certifies a bound on their TV distance. -/
private theorem common_part (P D C : Ω → ℝ) (hP : ∑ x, P x = 1)
    (hD : ∑ x, D x = 1) (hCP : ∀ x, C x ≤ P x) (hCD : ∀ x, C x ≤ D x) :
    (∑ x, |P x - D x|) / 2 ≤ 1 - ∑ x, C x := by
  have h : (∑ x, |P x - D x|) ≤ ∑ x, (P x + D x - 2 * C x) := by
    refine sum_le_sum fun x _ => abs_le.mpr ?_
    constructor <;> linarith [hCP x, hCD x]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hP, hD] at h
  linarith

/-- If the discrepancy on `T` is bounded simultaneously on a space of tests including
the constant one, some probability matches all those tests exactly. Its TV distance
to the original candidate is at most the discarded reference mass plus twice the
discrepancy bound, divided by `1 + c`. Zero reference masses are allowed. -/
theorem positive_correction (U D : Ω → ℝ) (T : Finset Ω)
    (H : Submodule ℝ (Ω → ℝ)) (c : ℝ) (hc : 0 ≤ c) (h1 : (1 : Ω → ℝ) ∈ H)
    (hU : ∀ x, 0 ≤ U x) (sU : ∑ x, U x = 1) (hD : ∀ x, 0 ≤ D x) (sD : ∑ x, D x = 1)
    (hr : ∀ h ∈ H, |∑ x ∈ T, (D x - U x) * h x| ≤ c * ∑ x, U x * |h x|) :
    ∃ P : Ω → ℝ, (∀ x, 0 ≤ P x) ∧ (∑ x, P x = 1) ∧
      (∀ h ∈ H, (∑ x, P x * h x) = ∑ x, U x * h x) ∧
      (∑ x, |P x - D x|) / 2 ≤ (1 - (∑ x ∈ T, U x) + 2 * c) / (1 + c) := by
  have hpos : 0 < 1 + c := by linarith
  obtain ⟨a, ha, heq⟩ := extend_discrepancy U D T H c hc hU hr
  let P (x : Ω) := ((if x ∈ T then D x - U x else 0) + ((1 + c) * U x - a x)) / (1 + c)
  let C (x : Ω) := (if x ∈ T then D x else 0) / (1 + c)
  have hCP (x : Ω) : C x ≤ P x := by
    apply div_le_div_of_nonneg_right _ hpos.le
    split <;> linarith [ha x, hU x]
  have hCD (x : Ω) : C x ≤ D x := by
    apply (div_le_iff₀ hpos).mpr
    split <;> nlinarith [hD x]
  have hP (x : Ω) : 0 ≤ P x := by
    refine le_trans (div_nonneg ?_ hpos.le) (hCP x)
    split <;> simp [hD x]
  have hm (h : Ω → ℝ) (hh : h ∈ H) : (∑ x, P x * h x) = ∑ x, U x * h x := by
    simp only [P, div_mul_eq_mul_div, ← sum_div, add_mul, sub_mul, ite_mul,
      zero_mul, sum_add_distrib, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter,
      univ_inter, mul_assoc, ← mul_sum]
    have he := heq h hh
    rw [he, ← sum_sub_distrib]
    simp only [sub_mul]
    field_simp
    ring
  have sP : ∑ x, P x = 1 := by simpa [sU] using hm 1 h1
  refine ⟨P, hP, sP, hm, (common_part P D C sP sD hCP hCD).trans ?_⟩
  have hT := hr 1 h1
  simp only [Pi.one_apply, mul_one, abs_one, sU, sum_sub_distrib] at hT
  simp only [C, ← sum_div, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [sub_div' hpos.ne', div_le_div_iff_of_pos_right hpos]
  linarith [(abs_le.mp hT).1]

end
end MinimaxTesting.Correction
