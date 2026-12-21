import Statement
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith

/-!
Pointwise power norm inequalities for T1. The vector can have zero entries.
No duality or probabilistic assumptions are needed for these inequalities.
-/

set_option autoImplicit false

namespace MinimaxTesting.Power

noncomputable section

variable {M : ℕ}

/-- The power norm used on nonnegative weighted likelihoods. -/
def norm (p : ℝ) (u : Fin M → ℝ) : ℝ :=
  (∑ i, (u i) ^ p) ^ p⁻¹

/-- Simultaneous interpolation and dimension bounds at every real order at least one. -/
theorem interpolation (hne : (Finset.univ : Finset (Fin M)).Nonempty)
    {p : ℝ} (hp : 1 ≤ p) {u : Fin M → ℝ} (hu : ∀ i, 0 ≤ u i) :
    let m := Finset.univ.sup' hne u
    let q := ∑ i, u i
    m ≤ norm p u ∧
      norm p u ≤ m ^ (1 - p⁻¹) * q ^ p⁻¹ ∧
      norm p u ≤ (M : ℝ) ^ p⁻¹ * m := by
  intro m q
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hmq (i : Fin M) : u i ≤ m := Finset.le_sup' u (Finset.mem_univ i)
  have hm : 0 ≤ m := by
    obtain ⟨i, _⟩ := hne
    exact (hu i).trans (hmq i)
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => hu i
  have hsum : 0 ≤ ∑ i, (u i) ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hu i) p
  unfold norm
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sup'_le hne u fun i hi => ?_
    exact (Real.le_rpow_inv_iff_of_pos (hu i) hsum hp').mpr
      (Finset.single_le_sum (f := fun j => (u j) ^ p)
        (fun j _ => Real.rpow_nonneg (hu j) p) hi)
  · have hterm (i : Fin M) : (u i) ^ p ≤ m ^ (p - 1) * u i := by
      calc
        _ = (u i) ^ (p - 1) * u i := by
          have he := Real.rpow_add_of_nonneg (hu i) (sub_nonneg.mpr hp) zero_le_one
          rw [sub_add_cancel, Real.rpow_one] at he
          exact he
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hu i) (hmq i) (sub_nonneg.mpr hp)) (hu i)
    have htotal : (∑ i, (u i) ^ p) ≤ m ^ (p - 1) * q := by
      dsimp [q]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hterm i
    have hexp : (p - 1) * p⁻¹ = 1 - p⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ hp'.ne', one_mul]
    calc
      _ ≤ (m ^ (p - 1) * q) ^ p⁻¹ :=
        Real.rpow_le_rpow hsum htotal (inv_nonneg.mpr hp'.le)
      _ = _ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hm _) hq, ← Real.rpow_mul hm, hexp]
  · have htotal : (∑ i, (u i) ^ p) ≤ (M : ℝ) * m ^ p := by
      calc
        _ ≤ ∑ _ : Fin M, m ^ p :=
          Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hu i) (hmq i) hp'.le
        _ = _ := by simp
    calc
      _ ≤ ((M : ℝ) * m ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow hsum htotal (inv_nonneg.mpr hp'.le)
      _ = _ := by
        rw [Real.mul_rpow (Nat.cast_nonneg M) (Real.rpow_nonneg hm _),
          Real.rpow_rpow_inv hm hp'.ne']

/-- The choice of order M+2 gives a dimension factor at most two. -/
theorem dimension_factor (M : ℕ) :
    (M : ℝ) ^ ((M : ℝ) + 2)⁻¹ ≤ 2 := by
  have hM : M ≤ 2 ^ (M + 2) :=
    (Nat.le_add_right M 2).trans Nat.lt_two_pow_self.le
  have h : (M : ℝ) ≤ (2 : ℝ) ^ (M + 2) := by exact_mod_cast hM
  have hpos : 0 < (M : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  refine (Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg M) (by norm_num) hpos).mpr ?_
  rw [← Real.rpow_natCast] at h
  simpa using h

/-- For orders at least four, quantitative slack remains in the square root bound. -/
theorem success_margin {s p : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : 4 ≤ p) :
    Real.sqrt s * (1 - s) / 4 ≤ Real.sqrt s - s ^ (1 - p⁻¹) := by
  have hi : p⁻¹ ≤ (4 : ℝ)⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr hp
  have hpow := Real.rpow_le_rpow_of_exponent_ge' hs hs'
    (show (0 : ℝ) ≤ 1 / 2 + 1 / 4 by norm_num)
    (show (1 : ℝ) / 2 + 1 / 4 ≤ 1 - p⁻¹ by linarith)
  rw [Real.rpow_add_of_nonneg hs (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow] at hpow
  have hquarter : Real.sqrt (Real.sqrt s) = s ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs]
    norm_num
  rw [← hquarter] at hpow
  have hlin : 1 - s ≤ 4 * (1 - Real.sqrt (Real.sqrt s)) := by
    linarith [Real.sq_sqrt hs, Real.sq_sqrt (Real.sqrt_nonneg s),
      sq_nonneg (1 - Real.sqrt s), sq_nonneg (1 - Real.sqrt (Real.sqrt s))]
  linarith [mul_le_mul_of_nonneg_left hlin (Real.sqrt_nonneg s)]


open MeasureTheory

/-- Integral interpolation when the sum of the nonnegative coordinates has mass one.
The law and observation space are arbitrary. -/
theorem integral_interpolation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hne : (Finset.univ : Finset (Fin M)).Nonempty) {p : ℝ} (hp : 1 ≤ p)
    {u : Fin M → Ω → ℝ} (hu : ∀ i x, 0 ≤ u i x) (hmeas : ∀ i, Measurable (u i))
    (hint : ∀ i, Integrable (u i) μ) (hmass : (∫ x, ∑ i, u i x ∂μ) = 1) :
    let s := ∫ x, Finset.univ.sup' hne (fun i => u i x) ∂μ
    let h := ∫ x, norm p (fun i => u i x) ∂μ
    s ≤ h ∧ h ≤ s ^ (1 - p⁻¹) ∧ h ≤ (M : ℝ) ^ p⁻¹ * s := by
  intro s h
  let m (x : Ω) := Finset.univ.sup' hne (fun i => u i x)
  let q (x : Ω) := ∑ i, u i x
  let f (x : Ω) := norm p (fun i => u i x)
  have hm0 (x : Ω) : 0 ≤ m x := by
    obtain ⟨i, hi⟩ := hne
    exact (hu i x).trans (Finset.le_sup' (fun j => u j x) hi)
  have hq0 (x : Ω) : 0 ≤ q x := Finset.sum_nonneg fun i _ => hu i x
  have hm : Measurable m := by
    simpa only [m, ← Finset.sup'_apply] using
      (Finset.measurable_sup' hne (f := u) (fun i _ => hmeas i))
  have hq : Integrable q μ := integrable_finsetSum _ fun i _ => hint i
  have hmi : Integrable m μ := by
    refine hq.mono_nonneg hm.aestronglyMeasurable (.of_forall hm0) (.of_forall ?_)
    intro x
    exact Finset.sup'_le hne (fun i => u i x) fun i hi =>
      Finset.single_le_sum (f := fun j => u j x) (fun j _ => hu j x) hi
  have hs : 0 < s := by
    have hbound (x : Ω) : q x ≤ (M : ℝ) * m x := by
      calc
        _ ≤ ∑ _ : Fin M, m x :=
          Finset.sum_le_sum fun i hi => Finset.le_sup' (fun j => u j x) hi
        _ = _ := by simp
    have hle : (∫ x, q x ∂μ) ≤ ∫ x, (M : ℝ) * m x ∂μ :=
      integral_mono hq (hmi.const_mul M) hbound
    rw [integral_const_mul] at hle
    change (∫ x, q x ∂μ) = 1 at hmass
    rw [hmass] at hle
    by_contra! hc
    have hn := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) M) hc
    exact (not_lt.mpr hn) (zero_lt_one.trans_le hle)
  have hpoint (x : Ω) := interpolation hne hp (u := fun i => u i x) (fun i => hu i x)
  have hdim (x : Ω) : f x ≤ (M : ℝ) ^ p⁻¹ * m x := (hpoint x).2.2
  have hf : Measurable f := by
    exact (Finset.measurable_sum _ (fun i _ => (hmeas i).pow_const p)).pow_const p⁻¹
  have hfi : Integrable f μ :=
    (hmi.const_mul ((M : ℝ) ^ p⁻¹)).mono_nonneg hf.aestronglyMeasurable
      (.of_forall fun x => (hm0 x).trans (hpoint x).1) (.of_forall hdim)
  refine ⟨integral_mono hmi hfi (fun x => (hpoint x).1), ?_, ?_⟩
  · let a := 1 - p⁻¹
    let b := p⁻¹
    have ha : 0 ≤ a := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)
    have hb : 0 ≤ b := inv_nonneg.mpr (zero_le_one.trans hp)
    have hab : a + b = 1 := sub_add_cancel _ _
    have hbound (x : Ω) : f x ≤ s ^ a * (a * (m x / s) + b * q x) := by
      calc
        f x ≤ m x ^ a * q x ^ b := (hpoint x).2.1
        _ = s ^ a * ((m x / s) ^ a * q x ^ b) := by
          rw [← mul_assoc, ← Real.mul_rpow hs.le (div_nonneg (hm0 x) hs.le),
            mul_div_cancel₀ _ hs.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.geom_mean_le_arith_mean2_weighted ha hb
            (div_nonneg (hm0 x) hs.le) (hq0 x) hab) (Real.rpow_nonneg hs.le a)
    have hleft := (hmi.div_const s).const_mul a
    have hright := hq.const_mul b
    calc
      h ≤ ∫ x, s ^ a * (a * (m x / s) + b * q x) ∂μ :=
        integral_mono hfi ((hleft.add hright).const_mul _) hbound
      _ = s ^ a := by
        change (∫ x, q x ∂μ) = 1 at hmass
        have hmS : (∫ x, m x ∂μ) = s := rfl
        rw [integral_const_mul, integral_add hleft hright, integral_const_mul,
          integral_div, integral_const_mul, hmS, hmass, div_self hs.ne', mul_one,
          mul_one, hab, mul_one]
  · calc
      h ≤ ∫ x, (M : ℝ) ^ p⁻¹ * m x ∂μ := integral_mono hfi (hmi.const_mul _) hdim
      _ = _ := integral_const_mul _ _

end
end MinimaxTesting.Power
