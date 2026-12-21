import Statement.FormalMinimax

/-!
A decision rule for the common mixture that uses the weighted likelihood ratios.
On the exceptional measurable null set it outputs a fixed label, making the rule
normalized at every sample. No absolute continuity is needed for zero weights.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting.Experiment

noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M) (w : Weights M)

theorem ac_mixture (c : Fin M) (hw : 0 < w.val c) : E.sampleLaw c ≪ E.mixture w := by
  intro s hs
  unfold mixture at hs
  rw [sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)] at hs
  have ht := hs c (Finset.mem_univ _)
  rw [smul_apply, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (ENNReal.ofReal_pos.mpr hw).ne'

theorem posterior_rule :
    ∃ K : DecisionRule (Sample X n) M, ∀ c, ∀ᵐ x ∂(E.mixture w),
      ENNReal.ofReal (K.weight c x) =
        ENNReal.ofReal (w.val c) * (E.sampleLaw c).rnDeriv (E.mixture w) x := by
  let Q := E.mixture w
  let d (c : Fin M) := ENNReal.ofReal (w.val c) • (E.sampleLaw c).rnDeriv Q
  have hd (c : Fin M) : Measurable (d c) :=
    (Measure.measurable_rnDeriv _ _).const_smul _
  have hQ (c : Fin M) : Q.withDensity (d c) = ENNReal.ofReal (w.val c) • E.sampleLaw c := by
    unfold d
    rw [withDensity_smul _ (Measure.measurable_rnDeriv _ _)]
    rcases (w.nonnegative c).eq_or_lt with h | h
    · rw [← h, ENNReal.ofReal_zero, zero_smul, zero_smul]
    · rw [Measure.withDensity_rnDeriv_eq _ _ (E.ac_mixture w c h)]
  have hsum : Q.withDensity (∑ i, d i) = Q := by
    have ht : (∑' i, d i) = ∑ i, d i := tsum_fintype d
    rw [← ht, withDensity_tsum hd, Measure.sum_fintype]
    simp only [hQ]
    rfl
  have hd1 : ∀ᵐ x ∂Q, (∑ i, d i x) = 1 := by
    have hmeas : Measurable (∑ i, d i) := by
      rw [Finset.sum_fn]
      exact Finset.measurable_sum _ (fun i _ => hd i)
    have hr := Measure.rnDeriv_withDensity Q hmeas
    rw [hsum] at hr
    simpa only [Filter.EventuallyEq, Finset.sum_apply] using
      hr.symm.trans (Measure.rnDeriv_self Q)
  let b (c : Fin M) (x : Sample X n) := (d c x).toReal
  have hb (c : Fin M) : Measurable (b c) := (hd c).ennreal_toReal
  let good (x : Sample X n) := (∑ c, b c x) = 1
  have hgood : MeasurableSet {x | good x} :=
    measurableSet_eq_fun (Finset.measurable_sum _ (fun i _ => hb i)) measurable_const
  obtain ⟨j, _⟩ := E.labelsNonempty
  let L : DecisionRule (Sample X n) M := DecisionRule.fixed j
  let K : DecisionRule (Sample X n) M :=
    { weight := fun c x => if good x then b c x else L.weight c x
      measurable_weight := fun c => Measurable.ite hgood (hb c) (L.measurable_weight c)
      nonnegative := fun c x => by
        split
        · exact ENNReal.toReal_nonneg
        · exact L.nonnegative c x
      sum_one := fun x => by
        by_cases h : good x
        · simpa only [ite_eq_left h] using (show (∑ c, b c x) = 1 from h)
        · simpa only [ite_eq_right h] using L.sum_one x }
  refine ⟨K, fun c => ?_⟩
  filter_upwards [hd1] with x hx
  have htop : ∀ i ∈ Finset.univ, d i x ≠ ∞ :=
    ENNReal.sum_ne_top.mp (hx ▸ ENNReal.one_ne_top)
  have hg : good x := by
    unfold good b
    rw [← ENNReal.toReal_sum htop, hx, ENNReal.toReal_one]
  change ENNReal.ofReal (if good x then b c x else L.weight c x) = d c x
  rw [ite_eq_left hg]
  exact ENNReal.ofReal_toReal (htop c (Finset.mem_univ _))

def secondMoment (c : Fin M) : ℝ≥0∞ :=
  ∫⁻ x, ((E.sampleLaw c).rnDeriv (E.mixture w) x) ^ (2 : ℕ) ∂(E.mixture w)

theorem posterior_alpha (K : DecisionRule (Sample X n) M) (c : Fin M)
    (hK : ∀ᵐ x ∂(E.mixture w), ENNReal.ofReal (K.weight c x) =
      ENNReal.ofReal (w.val c) * (E.sampleLaw c).rnDeriv (E.mixture w) x)
    (hw : 0 < w.val c) :
    ENNReal.ofReal (E.alpha K c c) = ENNReal.ofReal (w.val c) * E.secondMoment w c := by
  unfold alpha secondMoment
  rw [ofReal_integral_eq_lintegral_ofReal (K.integrable_weight c _)
    (.of_forall (K.nonnegative c)),
    ← lintegral_rnDeriv_mul (E.ac_mixture w c hw)
      (K.measurable_weight c).ennreal_ofReal.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [hK] with x hx
  rw [hx, sq, mul_left_comm]

end

end MinimaxTesting.Experiment
