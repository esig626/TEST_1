import Statement
import Statement.PowerScalar
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Fourier inversion for expectations of a compactly supported power score. -/

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped FourierTransform RealInnerProductSpace SchwartzMap ContDiff

namespace MinimaxTesting.Power
noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {M : ℕ}

abbrev LogVector (M : ℕ) := EuclideanSpace ℝ (Fin M)

def phase (t z : LogVector M) : ℂ := Complex.exp (↑(2 * Real.pi * ⟪t, z⟫) * Complex.I)

def fourierValue (μ : Measure X) (z : X → LogVector M)
    (n : ℕ) (h : LogVector M → ℂ) : ℂ :=
  ∫ t, (∫ x, phase t (z x) ∂μ) ^ n * 𝓕 h t

theorem fourierValue_eq {μ : Measure X} [IsProbabilityMeasure μ]
    {z : X → LogVector M} (hz : Measurable z) (n : ℕ)
    {h : LogVector M → ℂ} (hc : HasCompactSupport h) (hd : ContDiff ℝ ∞ h) :
    fourierValue μ z n h =
      ∫ x, h (∑ j, z (x j)) ∂(Measure.pi (fun _ : Fin n => μ)) := by
  let P := Measure.pi (fun _ : Fin n => μ)
  let v (x : Sample X n) := ∑ j, z (x j)
  let F := hc.toSchwartzMap hd
  have hi : Integrable (𝓕 h) := (𝓕 F).integrable
  have hcont : Continuous (𝓕 h) := (𝓕 F).continuous
  have hv : Measurable v := Finset.measurable_sum _ fun j _ => hz.comp (measurable_pi_apply j)
  let g (t : LogVector M) (x : Sample X n) := phase t (v x) * 𝓕 h t
  have hmeas : Measurable (Function.uncurry g) := by
    have hphase : Continuous (fun y : LogVector M × LogVector M => phase y.1 y.2) := by
      unfold phase
      fun_prop
    exact (hphase.measurable.comp (measurable_fst.prodMk (hv.comp measurable_snd))).mul
      (hcont.measurable.comp measurable_fst)
  have hint : Integrable (Function.uncurry g) (volume.prod P) := by
    refine (hi.norm.comp_fst P).mono' hmeas.aestronglyMeasurable (.of_forall fun y => ?_)
    simp [Function.uncurry, g, phase, Complex.norm_exp]
  have hprod (t : LogVector M) (x : Sample X n) :
      phase t (v x) = ∏ j, phase t (z (x j)) := by
    simp only [phase, v, inner_sum, Finset.mul_sum, Complex.ofReal_sum,
      Finset.sum_mul, Complex.exp_sum]
  calc
    _ = ∫ t, ∫ x, g t x ∂P := by
      refine integral_congr_ae (.of_forall fun t => ?_)
      change (∫ x, phase t (z x) ∂μ) ^ n * 𝓕 h t = ∫ x, phase t (v x) * 𝓕 h t ∂P
      rw [integral_mul_const]
      simp_rw [hprod]
      rw [integral_fintype_prod_eq_pow (fun y => phase t (z y)), Fintype.card_fin]
    _ = ∫ x, (∫ t, g t x) ∂P := by
      exact integral_integral_swap hint
    _ = _ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      have hinv := (F.integrable.fourierInv_fourier_eq hi (hd.continuous.continuousAt
        (x := v x)))
      rw [Real.fourierInv_eq'] at hinv
      exact hinv

def cutoff (M : ℕ) (r : ℝ) : ContDiffBump (0 : LogVector M) :=
  ⟨|r| + 1, |r| + 2, by linarith [abs_nonneg r], by linarith⟩

def score (p : ℕ) (w : Weights M) (y : LogVector M) : ℝ :=
  Power.norm (p : ℝ) (fun i => w.val i * Real.exp (y i))

def scoreKernel (p : ℕ) (w : Weights M) (r : ℝ) (y : LogVector M) : ℂ :=
  ↑(cutoff M r y * score p w y)

theorem score_smooth (p : ℕ) (w : Weights M) : ContDiff ℝ ∞ (score p w) := by
  have hc (i : Fin M) : ContDiff ℝ ∞ (fun y : LogVector M =>
      (w.val i * Real.exp (y i)) ^ p) := by
    have he : ContDiff ℝ ∞ (fun y : LogVector M => y i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (contDiff_const.mul he.exp).pow _
  have hp (y : LogVector M) : (∑ i, (w.val i * Real.exp (y i)) ^ p) ≠ 0 := by
    have hex : ∃ i, 0 < w.val i := by
      by_contra! h
      have hsum := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
      rw [w.sum_one] at hsum
      exact zero_lt_one.not_ge hsum
    obtain ⟨i, hi⟩ := hex
    refine ne_of_gt (lt_of_lt_of_le (pow_pos (mul_pos hi (Real.exp_pos (y i))) p) ?_)
    exact Finset.single_le_sum (f := fun j => (w.val j * Real.exp (y j)) ^ p)
      (fun j _ => pow_nonneg (mul_nonneg (w.nonnegative j) (Real.exp_pos _).le) p)
      (Finset.mem_univ i)
  unfold score Power.norm
  simp only [Real.rpow_natCast]
  exact (ContDiff.sum (fun i _ => hc i)).rpow_const_of_ne hp

theorem scoreKernel_eq {μ : Measure X} [IsProbabilityMeasure μ]
    {z : X → LogVector M} (hz : Measurable z) (n p : ℕ) (w : Weights M) (r : ℝ) :
    (fourierValue μ z n (scoreKernel p w r)).re =
      ∫ x, cutoff M r (∑ j, z (x j)) * score p w (∑ j, z (x j))
        ∂(Measure.pi (fun _ : Fin n => μ)) := by
  have hc : HasCompactSupport (scoreKernel p w r) :=
    ((cutoff M r).hasCompactSupport.mul_right (f' := score p w)).comp_left
      (g := Complex.ofReal) (by simp)
  have hd : ContDiff ℝ ∞ (scoreKernel p w r) :=
    Complex.ofRealCLM.contDiff.comp ((cutoff M r).contDiff.mul (score_smooth p w))
  rw [fourierValue_eq hz n hc hd]
  simp only [scoreKernel, integral_complex_ofReal, Complex.ofReal_re]

theorem sup_cutoff {μ : Measure X} {v : X → LogVector M} (hv : Measurable v)
    {g : X → ℝ} (hg : Integrable g μ) (h₀ : ∀ x, 0 ≤ g x) :
    (⨆ r : ℝ, ∫ x, cutoff M r (v x) * g x ∂μ) = ∫ x, g x ∂μ := by
  let h (r : ℝ) (x : X) := cutoff M r (v x) * g x
  have hm (r : ℝ) : AEStronglyMeasurable (h r) μ :=
    ((cutoff M r).continuous.measurable.comp hv).aestronglyMeasurable.mul hg.1
  have hpos (r : ℝ) (x : X) : 0 ≤ h r x := mul_nonneg (cutoff M r).nonneg (h₀ x)
  have hle (r : ℝ) (x : X) : h r x ≤ g x :=
    mul_le_of_le_one_left (h₀ x) (cutoff M r).le_one
  have hu (r : ℝ) : (∫ x, h r x ∂μ) ≤ ∫ x, g x ∂μ :=
    integral_mono (hg.mono_nonneg (hm r) (.of_forall (hpos r)) (.of_forall (hle r))) hg (hle r)
  have ht : Tendsto (fun k : ℕ => ∫ x, h k x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    simp only [integral_eq_setToFun]
    refine tendsto_setToFun_of_dominated_convergence (dominatedFinMeasAdditive_weightedSMul μ)
      g (fun k => hm k) hg ?_ ?_
    · intro k
      refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (hpos k x)]
      exact hle k x
    · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖v x‖)]
        with k hk
      have hb : v x ∈ Metric.closedBall (0 : LogVector M) (cutoff M k).rIn := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hk.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      simp [h, (cutoff M k).one_of_mem_closedBall hb]
  have hb : BddAbove (Set.range fun r : ℝ => ∫ x, h r x ∂μ) := by
    refine ⟨∫ x, g x ∂μ, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact hu r
  exact le_antisymm (ciSup_le hu)
    (le_of_tendsto ht (.of_forall fun k => le_ciSup hb (k : ℝ)))

end
end MinimaxTesting.Power

