import Statement
import Statement.PowerTransform

/-! Explicit stopping rule for the single-observation moment expansion. -/

set_option autoImplicit false
open MeasureTheory Filter

namespace MinimaxTesting.Power

noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {M p : ℕ}

theorem rootPoly_residual (hp : 0 < p) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (k : ℝ) * (z - (rootPoly p k).eval z ^ p) ≤ (p : ℝ) * (rootPoly p k).eval z := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  induction k with
  | zero => simp [rootPoly]
  | succ k ih =>
    obtain ⟨hl, hu⟩ := rootPoly_bounds hp hz k
    have hpow := pow_le_pow_left₀ hl hu p
    rw [Real.rpow_inv_natCast_pow hz.1 hp.ne'] at hpow
    have hle : (rootPoly p k).eval z ≤ (rootPoly p (k + 1)).eval z := by
      rw [rootPoly_step]
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hpow) hp'.le)
    refine le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_left₀ hl hle p) z) (Nat.cast_nonneg _)) ?_
    rw [rootPoly_step, Nat.cast_succ, add_mul, one_mul, mul_add, mul_div_cancel₀ _ hp'.ne']
    exact add_le_add_left ih _

theorem rootPoly_error (hp : 0 < p) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} {η : ℝ} (hη : 0 ≤ η) (hk : (p : ℝ) ≤ k * η ^ p) :
    z ^ (p : ℝ)⁻¹ - (rootPoly p k).eval z ≤ η := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by
    by_contra! h
    exact (hp'.trans_le hk).not_ge (mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hη p))
  obtain ⟨hl, hu⟩ := rootPoly_bounds hp hz k
  have hpow := pow_add_pow_le hl (sub_nonneg.mpr hu) hp.ne'
  rw [add_sub_cancel, Real.rpow_inv_natCast_pow hz.1 hp.ne'] at hpow
  have hle := hu.trans (Real.rpow_le_one hz.1 hz.2 (inv_nonneg.mpr hp'.le))
  by_contra! h
  have hh := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hη hp.ne') hk'
  have hb := (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hpow) hk'.le).trans
    ((rootPoly_residual hp hz k).trans (mul_le_of_le_one_right hp'.le hle))
  exact hh.not_ge (hb.trans hk)

theorem letterPolynomial_error {μ : Measure X} [IsProbabilityMeasure μ]
    {f : Fin M → X → ℝ} (hf : ∀ i, Measurable (f i))
    (hunit : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) (w : Weights M) (n : ℕ)
    (hp : 0 < p) {k : ℕ} {η : ℝ} (hη : 0 ≤ η) (hk : (p : ℝ) ≤ k * η ^ p) :
    letterRoot μ f w n p - letterPolynomial μ f w n p (rootPoly p k) ∈ Set.Icc (0 : ℝ) η := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let a (x : Sample X n) := powerSum f w p x ^ (p : ℝ)⁻¹
  let b (x : Sample X n) := (rootPoly p k).eval (powerSum f w p x)
  have hb (x : Sample X n) : 0 ≤ b x ∧ b x ≤ a x := rootPoly_bounds hp (powerSum_unit hunit w hp x) k
  have ha (x : Sample X n) : a x ≤ 1 := Real.rpow_le_one (powerSum_unit hunit w hp x).1
    (powerSum_unit hunit w hp x).2 (inv_nonneg.mpr (Nat.cast_nonneg _))
  have ha' : Integrable a ν := (integrable_const (1 : ℝ)).mono_nonneg
    (((measurable_powerSum hf w n p).pow_const (p : ℝ)⁻¹).aestronglyMeasurable)
    (.of_forall fun x => (hb x).1.trans (hb x).2) (.of_forall ha)
  have hm : Measurable b := by
    unfold b
    simp_rw [Polynomial.eval_eq_sum_range]
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((measurable_powerSum hf w n p).pow_const j)
  have hb' : Integrable b ν := ha'.mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun x => (hb x).1) (.of_forall fun x => (hb x).2)
  rw [letterRoot_eq hf hunit w n hp, letterPolynomial_eq hf hunit w n hp]
  simp only [norm, Real.rpow_natCast]
  change (∫ x, a x ∂ν) - (∫ x, b x ∂ν) ∈ Set.Icc (0 : ℝ) η
  refine ⟨sub_nonneg.mpr (integral_mono hb' ha' (fun x => (hb x).2)), ?_⟩
  rw [← integral_sub ha' hb']
  refine le_trans (integral_mono (ha'.sub hb') (integrable_const η)
    (fun x => rootPoly_error hp (powerSum_unit hunit w hp x) hη hk)) ?_
  simp

end
end MinimaxTesting.Power

namespace MinimaxTesting.Power

/-- Each slot holds one one-observation integral, independent of the weights. -/
def MomentSlots (M d : ℕ) := Σ j : Fin (d+1), Fin j.val → Fin M

instance (M d : ℕ) : Fintype (MomentSlots M d) := by
  unfold MomentSlots
  infer_instance

theorem momentSlots_card (M d : ℕ) :
    Fintype.card (MomentSlots M d) = ∑ j ∈ Finset.range (d+1), M ^ j := by
  unfold MomentSlots
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  simp only [Fintype.card_fun, Fintype.card_fin]

end MinimaxTesting.Power
