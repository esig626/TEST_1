import Statement
import Statement.Direct.Sufficiency
import Statement.CertificateMean
import Statement.FormalDual
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! The characteristic function on the additive statistic. Record zeros
separately so that a vanished density is never reconstructed as exp 0. -/

set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal
namespace MinimaxTesting.Direct
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

abbrev Score (M : ℕ) := (Fin M → ℝ) × (Fin M → ℝ)

def encode (E : Experiment X n M) (x : X) : Score M :=
  (fun c => Real.log (E.letterDensity E.meanLaw c x),
   fun c => if E.letterDensity E.meanLaw c x = 0 then 1 else 0)

def decode (c : Fin M) (y : Score M) : ℝ≥0∞ :=
  if y.2 c = 0 then ENNReal.ofReal (Real.exp (y.1 c)) else 0

def transform (E : Experiment X n M) (c : Fin M) (t : StrongDual ℝ (Score M)) : ℂ :=
  (∫ x, Complex.exp (↑(t (encode E x)) * Complex.I) ∂(E.R c : Measure X)) ^ n

/-- Inverse characteristic function on its range. An exact analytical
operator. Its definition makes no assertion about effective inversion. -/
def invert (φ : StrongDual ℝ (Score M) → ℂ) : Measure (Score M) :=
  if h : ∃ ν : Measure (Score M), IsProbabilityMeasure ν ∧ charFunDual ν = φ
  then h.choose else 0

def law (E : Experiment X n M) (c : Fin M) := invert (transform E c)

def pool (E : Experiment X n M) (w : Weights M) : Measure (Score M) :=
  ∑ c, ENNReal.ofReal (w.val c) • law E c

def value (E : Experiment X n M) : ℝ :=
  sInf {ε : ℝ | ε ∈ Set.Ioc (0 : ℝ) 1 ∧
    (⨆ w : Weights M, ∑ c : Fin M,
      ⨆ a : Set.Ioi (1 : ℝ), contribution ε (law E c) (pool E w) a) ≤ 1}

/- The sample appears only in the proof of correctness. -/
variable (E : Experiment X n M)
def statistic (x : Sample X n) : Score M := ∑ j, encode E (x j)

theorem encode_measurable : Measurable (encode E) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun c => ?_)
    (measurable_pi_iff.mpr fun c => ?_)
  · exact (E.measurable_letterDensity E.meanLaw c).log
  · exact Measurable.ite (measurableSet_eq_fun (E.measurable_letterDensity E.meanLaw c)
      measurable_const) measurable_const measurable_const

theorem statistic_measurable : Measurable (statistic E) :=
  Finset.measurable_sum _ fun j _ => (encode_measurable E).comp (measurable_pi_apply j)

theorem decode_measurable (c : Fin M) : Measurable (decode c) :=
  Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply c).comp measurable_snd)
    measurable_const) (((measurable_pi_apply c).comp measurable_fst).exp.ennreal_ofReal)
    measurable_const

theorem decode_statistic (c : Fin M) (x : Sample X n) :
    decode c (statistic E x) = ENNReal.ofReal (E.productDensity E.meanLaw c x) := by
  let r (j : Fin n) := E.letterDensity E.meanLaw c (x j)
  have hr (i) : 0 ≤ r i := ENNReal.toReal_nonneg
  have hs : (statistic E x).2 c = ∑ j, if r j = 0 then (1 : ℝ) else 0 := by
    simp [statistic, Prod.snd_sum, Finset.sum_apply, encode, r]
  have ht : (statistic E x).1 c = ∑ j, Real.log (r j) := by
    simp [statistic, Prod.fst_sum, Finset.sum_apply, encode, r]
  change decode c (statistic E x) = ENNReal.ofReal (∏ j, r j)
  unfold decode
  rw [hs, ht, Real.exp_sum]
  by_cases h : ∃ j, r j = 0
  · obtain ⟨j, hj⟩ := h
    have hp : 0 < ∑ i, if r i = 0 then (1 : ℝ) else 0 := by
      apply Finset.sum_pos' (fun i _ => by split <;> simp)
      exact ⟨j, Finset.mem_univ _, by simp [hj]⟩
    rw [ite_eq_right hp.ne', Finset.prod_eq_zero (Finset.mem_univ j) hj, ENNReal.ofReal_zero]
  · push Not at h
    simp only [h, ↓reduceIte, Finset.sum_const_zero]
    exact congrArg ENNReal.ofReal (Finset.prod_congr rfl fun j _ =>
      Real.exp_log (lt_of_le_of_ne (hr j) (h j).symm))

theorem invert_eq (ν : Measure (Score M)) [IsProbabilityMeasure ν] :
    invert (charFunDual ν) = ν := by
  have h : ∃ μ : Measure (Score M), IsProbabilityMeasure μ ∧ charFunDual μ = charFunDual ν :=
    ⟨ν, inferInstance, rfl⟩
  rw [invert, dite_eq_left h]
  have := h.choose_spec.1
  exact Measure.ext_of_charFunDual h.choose_spec.2

theorem law_eq (c : Fin M) : law E c = (E.sampleLaw c).map (statistic E) := by
  have : IsProbabilityMeasure ((E.sampleLaw c).map (statistic E)) := by
    constructor
    rw [Measure.map_apply (statistic_measurable E) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hc : charFunDual ((E.sampleLaw c).map (statistic E)) = transform E c := by
    funext t
    rw [charFunDual_apply, integral_map (statistic_measurable E).aemeasurable
      (by fun_prop)]
    simp only [statistic, map_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      Experiment.sampleLaw]
    rw [integral_fintype_prod_eq_pow (fun x => Complex.exp (↑(t (encode E x)) * Complex.I)),
      Fintype.card_fin]
    rfl
  rw [law, ← hc, invert_eq]

theorem pool_eq (w : Weights M) : pool E w = (E.mixture w).map (statistic E) := by
  ext1 s hs
  simp only [pool, law_eq, Measure.map_apply (statistic_measurable E) hs, Experiment.mixture,
    sum_apply, smul_apply]

def base (E : Experiment X n M) := Measure.pi (fun _ : Fin n => (E.meanLaw : Measure X))

theorem sample_density (c : Fin M) :
    E.sampleLaw c = (base E).withDensity (decode c ∘ statistic E) := by
  rw [E.sampleLaw_withDensity E.meanLaw c (E.ac_meanLaw c)]
  simp only [Function.comp_def, decode_statistic, base]

def mixDensity (w : Weights M) : Score M → ℝ≥0∞ :=
  ∑ c, ENNReal.ofReal (w.val c) • decode c

theorem measurable_mixDensity (w : Weights M) : Measurable (mixDensity w) := by
  unfold mixDensity
  rw [Finset.sum_fn]
  exact Finset.measurable_sum _ fun c _ => (decode_measurable c).const_smul _

theorem pool_density (w : Weights M) :
    E.mixture w = (base E).withDensity (mixDensity w ∘ statistic E) := by
  let d (c : Fin M) := ENNReal.ofReal (w.val c) • (decode c ∘ statistic E)
  have hd (c) : Measurable (d c) :=
    ((decode_measurable c).comp (statistic_measurable E)).const_smul _
  have he : mixDensity w ∘ statistic E = ∑' c, d c := by
    rw [tsum_fintype]
    ext x
    simp [d, mixDensity, Finset.sum_apply]
  rw [he, withDensity_tsum hd, Measure.sum_fintype]
  unfold Experiment.mixture
  exact Finset.sum_congr rfl fun c _ => by
    rw [sample_density, ← withDensity_smul _ ((decode_measurable c).comp (statistic_measurable E))]

theorem contribution_eq (ε : ℝ) (c : Fin M) (w : Weights M) (a : Set.Ioi (1 : ℝ)) :
    contribution ε (law E c) (pool E w) a =
    contribution ε (E.sampleLaw c) (E.mixture w) a := by
  have : IsFiniteMeasure (base E) := by unfold base; infer_instance
  have hf := sufficient a _ _ _ (statistic_measurable E) (decode_measurable c)
    (measurable_mixDensity w) (sample_density E c) (pool_density E w)
  have hr := sufficient a _ _ _ (statistic_measurable E) (measurable_mixDensity w)
    (decode_measurable c) (pool_density E w) (sample_density E c)
  rw [law_eq, pool_eq]
  simp only [contribution, hf, hr]

theorem value_eq : value E = E.mixtureConverse := by
  simp only [value, contribution_eq, Experiment.mixtureConverse]

end
end MinimaxTesting.Direct
