import Statement
import Statement.FiniteMoments
import Statement.CertificateMean
import Statement.WeightGrid

/-! A finite weighted optimization from individual-observation moments. -/

set_option autoImplicit false
open MeasureTheory Filter

namespace MinimaxTesting.Experiment
noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}
variable (E : Experiment X n M)

/-- Evaluate the degree-truncated formula at one weight vector. -/
def momentValue (k : ℕ) (w : Weights M) : ℝ :=
  ((M : ℝ) + 1)^n * Power.letterPolynomial (E.meanLaw : Measure X)
    (E.cappedRatio E.meanLaw M) w n (M+2) (Power.rootPoly (M+2) k)

theorem momentValue_error (w : Weights M) {k : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hk : ((M + 2 : ℕ) : ℝ) ≤ k * η ^ (M+2)) :
    E.powerIntegral E.meanLaw ((M : ℝ) + 2) w - E.momentValue k w ∈
      Set.Icc (0 : ℝ) (((M : ℝ) + 1)^n * η) := by
  let μ := E.meanLaw
  let f := E.cappedRatio μ M
  have hp : 0 < M+2 := by omega
  have hb : 0 < (M : ℝ) + 1 := by positivity
  have hm (i : Fin M) : Measurable (f i) :=
    ((E.measurable_letterDensity μ i).min measurable_const).div_const _
  have hf (i : Fin M) (x : X) : f i x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (le_min ENNReal.toReal_nonneg hb.le) hb.le,
      (div_le_one hb).mpr (min_le_right _ _)⟩
  have ha : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => (μ : Measure X))),
      ∀ j i, E.letterDensity μ i (x j) ≤ (M : ℝ) := by
    exact ae_all_iff.mpr fun j =>
      (measurePreserving_eval (fun _ : Fin n => (μ : Measure X)) j).quasiMeasurePreserving.ae
        E.meanLaw_spec.2
  have hscale : E.powerIntegral μ ((M : ℝ) + 2) w =
      ((M : ℝ) + 1)^n * Power.letterRoot (μ : Measure X) f w n (M+2) := by
    rw [Power.letterRoot_eq hm hf w n hp, ← integral_const_mul, powerIntegral]
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [Power.norm_scale (v := fun i => w.val i * ∏ j, f i (x j)) hp
      (pow_nonneg hb.le n) (fun i =>
        mul_nonneg (w.nonnegative i) (Finset.prod_nonneg fun j _ => (hf i (x j)).1))]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    congr 1
    funext i
    change w.val i * (∏ j, E.letterDensity μ i (x j)) =
      ((M : ℝ) + 1)^n * (w.val i * ∏ j, (min (E.letterDensity μ i (x j)) ((M : ℝ) + 1) /
        ((M : ℝ) + 1)))
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ hb.ne')]
    exact congrArg (w.val i * ·) (Finset.prod_congr rfl fun j _ =>
      (min_eq_left ((hx j i).trans (le_add_of_nonneg_right zero_le_one))).symm)
  have h := Power.letterPolynomial_error (μ := (μ : Measure X)) hm hf w n hp hη hk
  rw [hscale, momentValue, ← mul_sub]
  exact ⟨mul_nonneg (pow_nonneg hb.le n) h.1, mul_le_mul_of_nonneg_left h.2 (pow_nonneg hb.le n)⟩

end
end MinimaxTesting.Experiment
