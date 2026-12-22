import Statement
import Statement.CertificateMean
import Statement.FormalDual

/-! Bounded smooth ratio tests for the actual mixture.
The denominator perturbation also bounds the test when all laws vanish. -/
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
namespace MinimaxTesting.Direct
noncomputable section
open Experiment
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

def blend (w : Weights M) (y : Power.LogVector M) :=
  ∑ i, w.val i * Real.exp (y i)

def ratio (s t A B : ℝ) := (A / (B + t * (1 + A))) ^ s

def kernel (u v : Weights M) (s t : ℝ) (y : Power.LogVector M) :=
  ratio s t (blend u y) (blend v y)

def test (u v : Weights M) (s t r : ℝ) (y : Power.LogVector M) : ℂ :=
  ↑(Power.cutoff M r y * kernel u v s t y)

def smoothed (E : Experiment X n M) (u v : Weights M) (s t d : ℝ) : ℝ :=
  ∑ i, u.val i * (⨆ r : ℝ, (Power.fourierValue (E.R i : Measure X)
    (E.logVector E.meanLaw d) n (test u v s t r)).re)

theorem blend_pos (w : Weights M) (y : Power.LogVector M) : 0 < blend w y := by
  have he : ∃ i, 0 < w.val i := by
    by_contra! h
    exact zero_lt_one.not_ge (w.sum_one ▸ Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
      : (1 : ℝ) ≤ 0)
  obtain ⟨i, hi⟩ := he
  exact Finset.sum_pos' (fun j _ => mul_nonneg (w.nonnegative j) (Real.exp_pos _).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (Real.exp_pos _)⟩

theorem blend_smooth (w : Weights M) : ContDiff ℝ ∞ (blend w) := by
  refine ContDiff.sum fun i _ => contDiff_const.mul (ContDiff.exp ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem kernel_smooth (u v : Weights M) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (kernel u v s t) := by
  have hb (y : Power.LogVector M) : 0 < blend v y + t * (1 + blend u y) :=
    add_pos (blend_pos v y) (mul_pos ht (add_pos zero_lt_one (blend_pos u y)))
  exact ((blend_smooth u).div ((blend_smooth v).add
    (contDiff_const.mul (contDiff_const.add (blend_smooth u)))) (fun y => (hb y).ne')).rpow_const_of_ne
    (fun y => (div_pos (blend_pos u y) (hb y)).ne')

theorem ratio_bounds {s t A B : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ratio s t A B ∈ Set.Icc (0 : ℝ) ((1 / t) ^ s) := by
  have hd : 0 < B + t * (1 + A) := by positivity
  refine ⟨Real.rpow_nonneg (div_nonneg ha hd.le) _,
    Real.rpow_le_rpow (div_nonneg ha hd.le) ((div_le_div_iff₀ hd ht).mpr ?_) hs⟩
  nlinarith

variable (E : Experiment X n M)
def mass (w : Weights M) (d : ℝ) (x : Sample X n) :=
  ∑ i, w.val i * ∏ j, (E.letterDensity E.meanLaw i (x j) + d)

def body (u v : Weights M) (s t d : ℝ) (x : Sample X n) :=
  ratio s t (mass E u d x) (mass E v d x)

theorem mass_nonneg (w : Weights M) {d : ℝ} (hd : 0 ≤ d) (x : Sample X n) :
    0 ≤ mass E w d x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (w.nonnegative i)
    (Finset.prod_nonneg fun _ _ => add_nonneg ENNReal.toReal_nonneg hd)

theorem mass_measurable (w : Weights M) (d : ℝ) : Measurable (mass E w d) := by
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul
    (Finset.measurable_prod Finset.univ (f := fun j (x : Sample X n) => E.letterDensity E.meanLaw i (x j) + d) fun j _ =>
      ((E.measurable_letterDensity E.meanLaw i).comp (measurable_pi_apply j)).add_const d)

theorem body_measurable (u v : Weights M) (s t d : ℝ) : Measurable (body E u v s t d) :=
  ((mass_measurable E u d).div ((mass_measurable E v d).add
    (measurable_const.mul (measurable_const.add (mass_measurable E u d))))).pow_const _

theorem body_bounds (u v : Weights M) {s t d : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hd : 0 ≤ d)
    (x : Sample X n) : body E u v s t d x ∈ Set.Icc (0 : ℝ) ((1/t)^s) :=
  ratio_bounds hs ht (mass_nonneg E u hd x) (mass_nonneg E v hd x)

theorem body_integrable (u v : Weights M) {s t d : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hd : 0 ≤ d) (P : Measure (Sample X n)) [IsFiniteMeasure P] :
    Integrable (body E u v s t d) P := by
  refine (integrable_const ((1/t)^s)).mono' (body_measurable E u v s t d).aestronglyMeasurable
    (.of_forall fun x => ?_)
  obtain ⟨hl,hu⟩ := body_bounds E u v hs ht hd x
  rw [Real.norm_of_nonneg hl]
  exact hu

theorem blend_eq (w : Weights M) (d : ℝ) (x : Sample X n) :
    blend w (∑ j, E.logVector E.meanLaw d (x j)) = mass E w (perturb d) x := by
  unfold blend mass
  refine Finset.sum_congr rfl fun i _ => congrArg (fun z => w.val i * z) ?_
  change Real.exp (EuclideanSpace.proj (𝕜 := ℝ) i (∑ j, E.logVector E.meanLaw d (x j))) = _
  rw [map_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun _ _ =>
    Real.exp_log (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (perturb_pos d))

theorem smoothed_eq (u v : Weights M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (d : ℝ) :
    smoothed E u v s t d = ∫ x, body E u v s t (perturb d) x ∂(E.mixture u) := by
  rw [Experiment.mixture, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (u.nonnegative i), smul_eq_mul]
    congr 1
    have he (r : ℝ) :
        (Power.fourierValue (E.R i : Measure X) (E.logVector E.meanLaw d) n (test u v s t r)).re =
        ∫ x, Power.cutoff M r (∑ j, E.logVector E.meanLaw d (x j)) *
          body E u v s t (perturb d) x ∂(E.sampleLaw i) := by
      have hc : HasCompactSupport (test u v s t r) :=
        ((Power.cutoff M r).hasCompactSupport.mul_right (f' := kernel u v s t)).comp_left
          (g := Complex.ofReal) (by simp)
      have hd : ContDiff ℝ ∞ (test u v s t r) :=
        Complex.ofRealCLM.contDiff.comp ((Power.cutoff M r).contDiff.mul (kernel_smooth u v s ht))
      rw [Power.fourierValue_eq (E.measurable_logVector E.meanLaw d) n hc hd]
      simp only [test, kernel, blend_eq, body, Experiment.sampleLaw, integral_complex_ofReal,
        Complex.ofReal_re]
    simp_rw [he]
    exact Power.sup_cutoff
      (Finset.measurable_sum _ fun j _ =>
        (E.measurable_logVector E.meanLaw d).comp (measurable_pi_apply j))
      (body_integrable E u v hs ht (perturb_pos d).le (E.sampleLaw i))
      (fun x => (body_bounds E u v hs ht (perturb_pos d).le x).1)
  · exact fun i _ => (body_integrable E u v hs ht (perturb_pos d).le
      (E.sampleLaw i)).smul_measure ENNReal.ofReal_ne_top

theorem perturb_limit : Tendsto (fun k : ℕ => perturb k) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ))
      (g := fun k => (k : ℝ) + 1) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, perturb, Nat.abs_cast] using h

def bounded (u v : Weights M) (s t : ℝ) :=
  limUnder atTop (fun d : ℕ => smoothed E u v s t d)

theorem bounded_eq (u v : Weights M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    bounded E u v s t = ∫ x, body E u v s t 0 x ∂(E.mixture u) := by
  unfold bounded
  simp_rw [smoothed_eq E u v hs ht]
  apply Tendsto.limUnder_eq
  simp only [integral_eq_setToFun]
  refine tendsto_setToFun_of_dominated_convergence (dominatedFinMeasAdditive_weightedSMul (E.mixture u))
    (fun _ => (1/t)^s) (fun k => (body_measurable E u v s t (perturb k)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro k
    refine .of_forall fun x => ?_
    obtain ⟨hl, hu⟩ := body_bounds E u v hs ht (perturb_pos k).le x
    rw [Real.norm_of_nonneg hl]
    exact hu
  · refine .of_forall fun x => ?_
    have hm (w : Weights M) : Continuous (fun d => mass E w d x) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul
        (continuous_finsetProd Finset.univ (f := fun j (d : ℝ) => E.letterDensity E.meanLaw i (x j) + d) fun _ _ => continuous_const.add continuous_id)
    have hn : 0 < mass E v 0 x + t * (1 + mass E u 0 x) :=
      add_pos_of_nonneg_of_pos (mass_nonneg E v le_rfl x)
        (mul_pos ht (add_pos_of_pos_of_nonneg zero_lt_one (mass_nonneg E u le_rfl x)))
    have h : ContinuousAt (fun d => body E u v s t d x) 0 :=
      ((hm u).continuousAt.div ((hm v).continuousAt.add
        (continuousAt_const.mul (continuousAt_const.add (hm u).continuousAt))) hn.ne').rpow_const
        (Or.inr hs)
    exact h.tendsto.comp perturb_limit

end
end MinimaxTesting.Direct
