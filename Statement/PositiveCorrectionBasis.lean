import Statement
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith

/-! Auerbach's determinant argument and truncation for weighted absolute moments. -/

set_option autoImplicit false
open Module Finset
open scoped Classical

namespace MinimaxTesting.Correction
noncomputable section

/-- A basis in the unit ball of a positive homogeneous function with compact
unit ball, whose coordinates each have magnitude at most one on that ball. -/
private theorem max_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (m : E → ℝ) (hm : ∀ x, x ≠ 0 → 0 < m x)
    (hsm : ∀ (a : ℝ) x, m (a • x) = |a| * m x)
    (hc : IsCompact {x | m x ≤ 1}) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i, m (b i) ≤ 1) ∧
      ∀ v i, |b.repr v i| ≤ m v := by
  let ι := Fin (finrank ℝ E)
  let e := finBasis ℝ E
  let S : Set (ι → E) := Set.univ.pi (fun _ => {x | m x ≤ 1})
  have hcS : IsCompact S := isCompact_univ_pi fun _ => hc
  have ha (i : ι) : 0 < m (e i) := hm _ (e.ne_zero i)
  let w (i : ι) : ℝˣ := Units.mk0 (m (e i))⁻¹ (inv_ne_zero (ha i).ne')
  have he : (e.unitsSMul w : ι → E) ∈ S := by
    intro i _
    rw [Basis.unitsSMul_apply]
    change m ((m (e i))⁻¹ • e i) ≤ 1
    rw [hsm, abs_of_pos (inv_pos.mpr (ha i)), inv_mul_cancel₀ (ha i).ne']
  have hd : Continuous fun v : ι → E => |e.det v| :=
    e.continuous_toMatrix.matrix_det.abs
  obtain ⟨z, hz, hmax⟩ := hcS.exists_isMaxOn ⟨_, he⟩ hd.continuousOn
  have hp : 0 < |e.det z| :=
    lt_of_lt_of_le (abs_pos.mpr (e.isUnit_det (e.unitsSMul w)).ne_zero) (hmax he)
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp hp))
  let b := Basis.mk hli hsp.ge
  refine ⟨b, ?_, ?_⟩
  · intro i
    rw [show b i = z i from Basis.mk_apply hli hsp.ge i]
    exact hz i (Set.mem_univ i)
  intro v i
  by_cases hv : v = 0
  · have hz0 : m 0 = 0 := by simpa using hsm 0 0
    simp [hv, hz0]
  have hvp := hm v hv
  let u := (m v)⁻¹ • v
  have hu : m u ≤ 1 := by
    rw [show u = _ from rfl, hsm, abs_of_pos (inv_pos.mpr hvp), inv_mul_cancel₀ hvp.ne']
  have huS : Function.update z i u ∈ S := by
    intro j hj
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact hu
    rw [Function.update_of_ne h]
    exact hz j hj
  have hcoord : e.det z * b.coord i u = e.det (Function.update z i u) :=
    LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update hli hsp.ge i) u
  have hle : |e.det z * b.coord i u| ≤ |e.det z| := hcoord ▸ hmax huS
  rw [abs_mul] at hle
  have hle' : |b.coord i u| ≤ 1 := (mul_le_mul_iff_right₀ hp).mp (by simpa using hle)
  unfold u at hle'
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hvp),
      inv_mul_le_iff₀ hvp, mul_one, Basis.coord_apply] at hle'
  exact hle'

variable {Ω : Type*} [Fintype Ω]

private theorem sensitivity (U : Ω → ℝ) (hU : ∀ x, 0 < U x)
    (H : Submodule ℝ (Ω → ℝ)) :
    ∃ s : Ω → ℝ, (∀ x, 0 ≤ s x) ∧ (∑ x, U x * s x) ≤ (finrank ℝ H : ℝ) ∧
      ∀ h ∈ H, ∀ x, |h x| ≤ s x * ∑ y, U y * |h y| := by
  let m (v : H) := ∑ x, U x * |v.val x|
  have hm (v : H) (hv : v ≠ 0) : 0 < m v := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (show v.val ≠ 0 from fun h => hv (Subtype.ext h))
    exact lt_of_lt_of_le (mul_pos (hU x) (abs_pos.mpr hx))
      (single_le_sum (f := fun y => U y * |v.val y|)
        (fun y _ => mul_nonneg (hU y).le (abs_nonneg _)) (mem_univ x))
  have hsm (a : ℝ) (v : H) : m (a • v) = |a| * m v := by
    simp [m, mul_sum, abs_mul, mul_left_comm]
  have hc : IsCompact {v : H | m v ≤ 1} := by
    let := FiniteDimensional.proper ℝ H
    have hcm : Continuous m := by
      unfold m
      exact continuous_finsetSum _ fun x _ =>
        continuous_const.mul (((continuous_apply x).comp continuous_subtypeVal).abs)
    let R := ∑ x, (U x)⁻¹
    have hR (x : Ω) : (U x)⁻¹ ≤ R :=
      single_le_sum (f := fun y => (U y)⁻¹)
        (fun y _ => (inv_pos.mpr (hU y)).le) (mem_univ x)
    refine (isCompact_closedBall (0 : H) R).of_isClosed_subset
      (isClosed_le hcm continuous_const) ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, ← Submodule.norm_coe]
    refine (pi_norm_le_iff_of_nonneg (show 0 ≤ R from
      sum_nonneg fun y _ => (inv_pos.mpr (hU y)).le)).mpr fun x => ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (hR x)
    rw [← one_div, le_div_iff₀ (hU x), mul_comm]
    exact le_trans (single_le_sum (f := fun y => U y * |v.val y|)
      (fun y _ => mul_nonneg (hU y).le (abs_nonneg _)) (mem_univ x)) hv
  obtain ⟨b, hb, hb'⟩ := max_basis m hm hsm hc
  let s (x : Ω) := ∑ i, |(b i).val x|
  refine ⟨s, fun x => sum_nonneg fun _ _ => abs_nonneg _, ?_, ?_⟩
  · simp only [s, mul_sum]
    rw [sum_comm]
    exact (sum_le_sum (s := univ) fun i _ => hb i).trans (by simp)
  · intro h hh x
    let v : H := ⟨h, hh⟩
    have hx : (∑ i, b.repr v i * (b i).val x) = h x := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, v] using congrArg (fun w : H => w.val x) (b.sum_repr v)
    rw [← hx]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold s
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hb' v i) (abs_nonneg _)

/-- Truncate on a common set that discards at most η reference mass.
On the retained set the second moment of every test is bounded in terms
of its first absolute moment on the whole space. -/
theorem truncate (U : Ω → ℝ) (hU : ∀ x, 0 < U x) (sU : ∑ x, U x = 1)
    (H : Submodule ℝ (Ω → ℝ)) (hk : 0 < finrank ℝ H) (η : ℝ) (hη : 0 < η) :
    ∃ T : Finset Ω, 1 - (∑ x ∈ T, U x) ≤ η ∧
      ∀ h ∈ H, (∑ x ∈ T, U x * (h x)^2) ≤
        (finrank ℝ H : ℝ) / η * (∑ x, U x * |h x|)^2 := by
  obtain ⟨s, hs, hsU, hbound⟩ := sensitivity U hU H
  let k : ℝ := finrank ℝ H
  have hk' : 0 < k := Nat.cast_pos.mpr hk
  let T := univ.filter fun x => s x ≤ k / η
  refine ⟨T, ?_, ?_⟩
  · have hb : (k / η) * (∑ x ∈ Tᶜ, U x) ≤ k := by
      rw [mul_sum]
      calc
        _ ≤ ∑ x ∈ Tᶜ, U x * s x := by
          refine sum_le_sum fun x hx => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa [T] using hx)) (hU x).le
        _ ≤ ∑ x, U x * s x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun x _ _ => mul_nonneg (hU x).le (hs x))
        _ ≤ k := hsU
    have he : 1 - ∑ x ∈ T, U x = ∑ x ∈ Tᶜ, U x := by
      linarith [sum_add_sum_compl T U]
    rw [he]
    apply (mul_le_mul_iff_right₀ (div_pos hk' hη)).mp
    rw [div_mul_cancel₀ _ hη.ne']
    exact hb
  · intro h hh
    let M := ∑ x, U x * |h x|
    have hM : 0 ≤ M := sum_nonneg fun x _ => mul_nonneg (hU x).le (abs_nonneg _)
    calc
      _ ≤ ∑ x ∈ T, (k / η * M) * (U x * |h x|) := by
        refine sum_le_sum fun x hx => ?_
        have hb : |h x| ≤ k / η * M := (hbound h hh x).trans
          (mul_le_mul_of_nonneg_right (mem_filter.mp hx).2 hM)
        rw [← sq_abs]
        calc
          _ = |h x| * (U x * |h x|) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hb (mul_nonneg (hU x).le (abs_nonneg _))
      _ ≤ (k / η * M) * M := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun x _ _ => mul_nonneg (hU x).le (abs_nonneg _)))
          (mul_nonneg (div_pos hk' hη).le hM)
      _ = _ := by rw [mul_assoc, ← sq]

end
end MinimaxTesting.Correction
