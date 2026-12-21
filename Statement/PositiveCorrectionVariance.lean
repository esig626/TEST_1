import Statement
import Statement.PositiveCorrection
import Statement.PositiveCorrectionBasis
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Convert a pointwise variance inequality to a simultaneous discrepancy bound
on one finite-dimensional space of tests. -/

set_option autoImplicit false
open Module Finset
open scoped Classical

namespace MinimaxTesting.Correction
noncomputable section

variable {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]

private theorem pick {w : Θ → ℝ} (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (a : Θ → ℝ) {B : ℝ} (ha : (∑ i, w i * a i) ≤ B) :
    ∃ i, 0 < w i ∧ a i ≤ B := by
  by_contra! hn
  obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero (sw.trans_ne one_ne_zero)
  have hp : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hj')
  have hs : 0 < ∑ i, w i * (a i - B) := by
    refine sum_pos' ?_ ⟨j, hj, mul_pos hp (sub_pos.mpr (hn j hp))⟩
    intro i _
    rcases (hw i).eq_or_lt with h|h
    · rw [← h, zero_mul]
    · exact (mul_pos h (sub_pos.mpr (hn i h))).le
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sw, one_mul] at hs
  exact (not_lt_of_ge ha) (sub_pos.mp hs)

/-- Pick a positive-weight index with operator norm controlled by the sum of
the variances on an orthonormal basis. -/
private theorem operator_estimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : Θ → E →ₗ[ℝ] ℝ)
    {w : Θ → ℝ} (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1) {δ : ℝ}
    (hv : ∀ v, (∑ i, w i * (F i v)^2) ≤ δ * ‖v‖^2) :
    ∃ i, 0 < w i ∧ ∀ v, (F i v)^2 ≤ (finrank ℝ E : ℝ) * δ * ‖v‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  let a (i : Θ) := ∑ j, (F i (b j))^2
  have h : (∑ i, w i * a i) ≤ (finrank ℝ E : ℝ) * δ := by
    simp only [a, mul_sum]
    rw [sum_comm]
    exact (sum_le_sum (s := univ) fun j _ => hv (b j)).trans
      (by simp [OrthonormalBasis.norm_eq_one])
  obtain ⟨i, hi, ha⟩ := pick hw sw a h
  refine ⟨i, hi, fun v => ?_⟩
  have hrep : F i v = ∑ j, F i (b j) * b.repr v j := by
    calc
      _ = F i (∑ j, b.repr v j • b j) := congrArg (F i) (b.sum_repr v).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have hnorm : (∑ j, b.repr v j ^ 2) = ‖v‖^2 := by
    have h' := EuclideanSpace.norm_sq_eq (b.repr v)
    simpa only [Real.norm_eq_abs, sq_abs, LinearIsometryEquiv.norm_map] using h'.symm
  rw [hrep]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun j => F i (b j)) (fun j => b.repr v j)).trans ?_
  rw [hnorm]
  exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)

/-- A single member of the finite family controls all tests in H simultaneously,
after restriction to an arbitrary retained set T. -/
theorem select_member (U : Ω → ℝ) (hU : ∀ x, 0 < U x)
    (D : Θ → Ω → ℝ) (w : Θ → ℝ) (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hv : ∀ f : Ω → ℝ, (∑ i, w i * (∑ x, (D i x - U x) * f x)^2) ≤
      δ * ∑ x, U x * (f x)^2)
    (H : Submodule ℝ (Ω → ℝ)) (T : Finset Ω) :
    ∃ i, 0 < w i ∧ ∀ h ∈ H, (∑ x ∈ T, (D i x - U x) * h x)^2 ≤
      (finrank ℝ H : ℝ) * δ * ∑ x ∈ T, U x * (h x)^2 := by
  let R : H →ₗ[ℝ] EuclideanSpace ℝ Ω :=
    { toFun h := WithLp.toLp 2 fun x => if x ∈ T then Real.sqrt (U x) * h.val x else 0
      map_add' h g := by
        ext x
        by_cases hx : x ∈ T <;> simp [hx, mul_add]
      map_smul' c h := by
        ext x
        by_cases hx : x ∈ T <;> simp [hx, mul_left_comm] }
  let V := LinearMap.range R
  let F (i : Θ) : V →ₗ[ℝ] ℝ :=
    { toFun v := ∑ x, (D i x - U x) * (v.val x / Real.sqrt (U x))
      map_add' v u := by simp [add_div, mul_add, sum_add_distrib]
      map_smul' c v := by simp [mul_div_assoc, mul_sum, mul_left_comm] }
  have hv' (v : V) : (∑ i, w i * (F i v)^2) ≤ δ * ‖v‖^2 := by
    refine (hv fun x => v.val x / Real.sqrt (U x)).trans_eq ?_
    rw [← Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (hU x).le,
        mul_div_cancel₀ _ (hU x).ne']
  obtain ⟨i, hi, hF⟩ := operator_estimate F hw sw hv'
  refine ⟨i, hi, fun h hh => ?_⟩
  let u : H := ⟨h, hh⟩
  let v : V := ⟨R u, u, rfl⟩
  have he : F i v = ∑ x ∈ T, (D i x - U x) * h x := by
    change (∑ x, (D i x - U x) * (R u x / Real.sqrt (U x))) = _
    rw [← univ_inter T, ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have hx : Real.sqrt (U x) ≠ 0 := (Real.sqrt_pos.mpr (hU x)).ne'
    by_cases hT : x ∈ T <;> simp [R, u, hT, hx]
  have hn : ‖v‖^2 = ∑ x ∈ T, U x * (h x)^2 := by
    rw [← Submodule.norm_coe, EuclideanSpace.norm_sq_eq, ← univ_inter T,
        ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hT : x ∈ T <;> simp [v, u, R, hT, Real.norm_eq_abs, mul_pow,
      Real.sq_sqrt (hU x).le]
  rw [← he, ← hn]
  exact (hF v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr R.finrank_range_le) hδ) (sq_nonneg _))

/-- Positive correction for a finite random family under a pointwise variance
bound. One positive-weight member is close to a probability matching all the
tests in H exactly. The denominator strengthens the estimate `η + 2 c`. -/
theorem variance_correction (U : Ω → ℝ) (hU : ∀ x, 0 < U x) (sU : ∑ x, U x = 1)
    (D : Θ → Ω → ℝ) (hD : ∀ i x, 0 ≤ D i x) (sD : ∀ i, ∑ x, D i x = 1)
    (w : Θ → ℝ) (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hv : ∀ f : Ω → ℝ, (∑ i, w i * (∑ x, (D i x - U x) * f x)^2) ≤
      δ * ∑ x, U x * (f x)^2)
    (H : Submodule ℝ (Ω → ℝ)) (h1 : (1 : Ω → ℝ) ∈ H) (η : ℝ) (hη : 0 < η) :
    let c := (finrank ℝ H : ℝ) * Real.sqrt (δ / η)
    ∃ (i : Θ) (P : Ω → ℝ), 0 < w i ∧ (∀ x, 0 ≤ P x) ∧ (∑ x, P x = 1) ∧
      (∀ h ∈ H, (∑ x, P x * h x) = ∑ x, U x * h x) ∧
      (∑ x, |P x - D i x|) / 2 ≤ (η + 2 * c) / (1 + c) := by
  intro c
  have hk : 0 < finrank ℝ H := by
    obtain ⟨x, _, _⟩ := exists_ne_zero_of_sum_ne_zero (sU.trans_ne one_ne_zero)
    apply finrank_pos_iff.mpr
    refine ⟨⟨⟨1, h1⟩, 0, ?_⟩⟩
    intro hz
    exact one_ne_zero (congrArg (fun h : H => h.val x) hz)
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨T, hT, ht⟩ := truncate U hU sU H hk η hη
  obtain ⟨i, hi, he⟩ := select_member U hU D w hw sw δ hδ hv H T
  have hr (h : Ω → ℝ) (hh : h ∈ H) :
      |∑ x ∈ T, (D i x - U x) * h x| ≤ c * ∑ x, U x * |h x| := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc
      (sum_nonneg fun x _ => mul_nonneg (hU x).le (abs_nonneg _)))).mp
    rw [sq_abs]
    refine (he h hh).trans ((mul_le_mul_of_nonneg_left (ht h hh)
      (mul_nonneg (Nat.cast_nonneg _) hδ)).trans_eq ?_)
    unfold c
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hδ hη.le)]
    ring
  obtain ⟨P, hP, sP, hm, hb⟩ := positive_correction U (D i) T H c hc h1
    (fun x => (hU x).le) sU (hD i) (sD i) hr
  exact ⟨i, P, hi, hP, sP, hm, hb.trans
    (div_le_div_of_nonneg_right (add_le_add_left hT _) (add_nonneg zero_le_one hc))⟩

end
end MinimaxTesting.Correction
