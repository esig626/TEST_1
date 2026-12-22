import Statement.Theorem4.Target
import Statement.FormalRules
import Statement.Imports.ProductIntegrals

/-! The decision-rule argument for the finite remainder of Theorem 4(i). -/
set_option autoImplicit false

open MeasureTheory Filter
open scoped Classical ENNReal

namespace MinimaxTesting.Theorem4
noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

private def prodD (R μ : Measure X) (x : Sample X n) : ℝ :=
  ∏ i, (R.rnDeriv μ (x i)).toReal

private theorem prodD_nonneg (R μ : Measure X) (x : Sample X n) :
    0 ≤ prodD R μ x :=
  Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)

/-- Change the product base measure. The common base R + Q need only be finite.
This extends the rectangle argument in Statement.FormalDual to finite bases. -/
private theorem integrate_prodD {R μ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure R]
    (h : R ≪ μ) {f : Sample X n → ℝ}
    (hf : Integrable f (Measure.pi fun _ : Fin n => R)) :
    Integrable (fun x => prodD R μ x * f x) (Measure.pi fun _ : Fin n => μ) ∧
    (∫ x, prodD R μ x * f x ∂(Measure.pi fun _ : Fin n => μ)) =
      ∫ x, f x ∂(Measure.pi fun _ : Fin n => R) := by
  have hm : Measurable (fun x : Sample X n => ENNReal.ofReal (prodD R μ x)) :=
    (Finset.measurable_prod _ fun i _ =>
      ((Measure.measurable_rnDeriv R μ).comp (measurable_pi_apply i)).ennreal_toReal).ennreal_ofReal
  have hw : (Measure.pi fun _ : Fin n => R) =
      (Measure.pi fun _ : Fin n => μ).withDensity (fun x => ENNReal.ofReal (prodD R μ x)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
    let d : Fin n → X → ℝ := fun _ y => (R.rnDeriv μ y).toReal
    have hd (i : Fin n) : Integrable (d i) (μ.restrict (s i)) :=
      Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)
    have hi : Integrable (fun x : Sample X n => prodD R μ x)
        (Measure.pi fun i => μ.restrict (s i)) :=
      Integrable.fintype_prod (f := d) hd
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (prodD_nonneg R μ))]
    unfold prodD
    rw [integral_fin_nat_prod_eq_prod (E := fun _ : Fin n => X) d]
    simp only [d, Measure.setIntegral_toReal_rnDeriv h]
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => measureReal_nonneg)]
    exact Finset.prod_congr rfl fun _ _ => ofReal_measureReal
  constructor
  · rw [hw, integrable_withDensity_iff_integrable_smul' hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
    simpa only [ENNReal.toReal_ofReal (prodD_nonneg R μ _), smul_eq_mul] using hf
  · rw [hw, integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (prodD_nonneg R μ _), smul_eq_mul]

private def leftEvent (R Q : ProbabilityMeasure X) (t : ℝ) : Set (Sample X n) :=
  {x | (∃ i, (densities R Q (x i)).1 = 0) ∨
       ((∀ i, (densities R Q (x i)).2 ≠ 0) ∧
        (∑ i : Fin n, Real.log ((densities R Q (x i)).1.toReal /
          (densities R Q (x i)).2.toReal)) ≤ t)}

private theorem leftEvent_measurable (R Q : ProbabilityMeasure X) (t : ℝ) :
    MeasurableSet (leftEvent (n := n) R Q t) := by
  let μ := (R : Measure X) + (Q : Measure X)
  have hr (i : Fin n) : Measurable (fun x : Sample X n => (densities R Q (x i)).1) :=
    (Measure.measurable_rnDeriv (R : Measure X) μ).comp (measurable_pi_apply i)
  have hq (i : Fin n) : Measurable (fun x : Sample X n => (densities R Q (x i)).2) :=
    (Measure.measurable_rnDeriv (Q : Measure X) μ).comp (measurable_pi_apply i)
  unfold leftEvent
  rw [Set.ofPred_or, Set.ofPred_and, Set.ofPred_exists, Set.ofPred_forall]
  exact (MeasurableSet.iUnion fun i => measurableSet_eq_fun (hr i) measurable_const).union
    ((MeasurableSet.iInter fun i => (measurableSet_eq_fun (hq i) measurable_const).compl).inter
      (measurableSet_le (Finset.measurable_sum _ fun i _ =>
        ((hr i).ennreal_toReal.div (hq i).ennreal_toReal).log) measurable_const))

/-- The null numerator branch gives a zero product. On the remaining event
the denominator is nonzero in every coordinate by the event definition. -/
private theorem leftEvent_density (R Q : ProbabilityMeasure X) (t : ℝ) :
    let μ := (R : Measure X) + (Q : Measure X)
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), x ∈ leftEvent R Q t →
      prodD R μ x ≤ Real.exp t * prodD Q μ x := by
  let μ := (R : Measure X) + (Q : Measure X)
  have ht (P : Measure X) [IsFiniteMeasure P] :
      ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i, P.rnDeriv μ (x i) ≠ ∞ :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae
        (Measure.rnDeriv_ne_top P μ)
  dsimp only
  filter_upwards [ht R, ht Q] with x hr hq hx
  by_cases h : ∃ i, (densities R Q (x i)).1 = 0
  · obtain ⟨i, hi⟩ := h
    have hz : prodD R μ x = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
      (congrArg ENNReal.toReal hi |>.trans ENNReal.toReal_zero)
    exact hz.le.trans (mul_nonneg (Real.exp_pos _).le (prodD_nonneg Q μ x))
  obtain ⟨hq0, hsum⟩ := Or.resolve_left hx h
  have hr' (i : Fin n) : 0 < (densities R Q (x i)).1.toReal :=
    ENNReal.toReal_pos (fun e => h ⟨i, e⟩) (hr i)
  have hq' (i : Fin n) : 0 < (densities R Q (x i)).2.toReal :=
    ENNReal.toReal_pos (hq0 i) (hq i)
  have he := Real.exp_le_exp.mpr hsum
  rw [Real.exp_sum] at he
  simp_rw [Real.exp_log (div_pos (hr' _) (hq' _))] at he
  rw [Finset.prod_div_distrib] at he
  exact (div_le_iff₀ (Finset.prod_pos (s := Finset.univ) (fun i _ => hq' i))).mp he

/-- The original event against one decision weight. -/
private theorem leftEvent_weight (R Q : ProbabilityMeasure X) (t : ℝ)
    (K : DecisionRule (Sample X n) M) (c : Fin M) :
    let P := Measure.pi fun _ : Fin n => (R : Measure X)
    let V := Measure.pi fun _ : Fin n => (Q : Measure X)
    P.real (leftEvent R Q t) - (1 - ∫ x, K.weight c x ∂P) ≤
      Real.exp t * ∫ x, K.weight c x ∂V := by
  let μ := (R : Measure X) + (Q : Measure X)
  let P := Measure.pi fun _ : Fin n => (R : Measure X)
  let V := Measure.pi fun _ : Fin n => (Q : Measure X)
  let S := leftEvent (n := n) R Q t
  have hr : (R : Measure X) ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right _
  have hq : (Q : Measure X) ≪ μ := by
    unfold μ
    rw [add_comm]
    exact Measure.AbsolutelyContinuous.rfl.add_right _
  have hs : MeasurableSet S := leftEvent_measurable R Q t
  have hi : Integrable (S.indicator (1 : Sample X n → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hs
  have hk : Integrable (fun x => 1 - K.weight c x) P :=
    (integrable_const _).sub (K.integrable_weight c P)
  let f := fun x => S.indicator (1 : Sample X n → ℝ) x - (1 - K.weight c x)
  have hf : Integrable f P := hi.sub hk
  have hfp : (∫ x, f x ∂P) = P.real S - (1 - ∫ x, K.weight c x ∂P) := by
    unfold f
    rw [integral_sub hi hk, integral_indicator_one hs,
      integral_sub (integrable_const _) (K.integrable_weight c P), integral_const,
      probReal_univ, one_smul]
  obtain ⟨h₁, e₁⟩ := integrate_prodD hr hf
  obtain ⟨h₂, e₂⟩ := integrate_prodD hq (K.integrable_weight c V)
  change P.real S - (1 - ∫ x, K.weight c x ∂P) ≤ Real.exp t * ∫ x, K.weight c x ∂V
  rw [← hfp, ← e₁, ← e₂, ← integral_const_mul]
  refine integral_mono_ae h₁ (h₂.const_mul _) ?_
  filter_upwards [leftEvent_density (n := n) R Q t] with x hx
  change prodD R μ x * f x ≤ Real.exp t * (prodD Q μ x * K.weight c x)
  by_cases h : x ∈ S
  · have he : f x = K.weight c x := by
      simp only [f, Set.indicator_of_mem h, Pi.one_apply, sub_sub_cancel]
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx h) (K.nonnegative c x)
  · have he : f x ≤ 0 := by
      simp only [f, Set.indicator_of_notMem h, zero_sub, neg_nonpos, sub_nonneg]
      exact K.weight_le_one c x
    exact (mul_nonpos_of_nonneg_of_nonpos (prodD_nonneg R μ x) he).trans
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (prodD_nonneg Q μ x) (K.nonnegative c x)))

/-- A common Q and a single normalised rule give a label with correction at most 1/n. -/
private theorem small_weight (E : Experiment X n M) (γ : ℝ) (hM : M = count n γ)
    (K : DecisionRule (Sample X n) M) (Q : ProbabilityMeasure X) :
    ∃ c, Real.exp ((n : ℝ) * γ - Real.log n) *
      (∫ x, K.weight c x ∂(Measure.pi fun _ : Fin n => (Q : Measure X))) ≤ 1 / (n : ℝ) := by
  let V := Measure.pi fun _ : Fin n => (Q : Measure X)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr E.n_pos
  have hsum : (∑ c, Real.exp ((n : ℝ) * γ - Real.log n) * ∫ x, K.weight c x ∂V) ≤
      ∑ _ : Fin M, (1 : ℝ) / n := by
    rw [← Finset.mul_sum, K.integral_sum V, mul_one, Real.exp_sub, Real.exp_log hn,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
      mul_one]
    apply div_le_div_of_nonneg_right _ hn.le
    rw [hM]
    exact Nat.le_ceil _
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le E.labelsNonempty hsum
  exact ⟨c, hc⟩

/-- Any pointwise lower bound for the exact event inherits the finite converse.
The proof makes no assumption about the number of queries or their accuracy. -/
theorem finite_of_pointwise {A : Procedure} (h : Pointwise.{u} A) : FiniteConverse.{u} A := by
  intro X inst n M E γ hγ hM
  apply le_csInf E.errors_nonempty
  rintro _ ⟨K, rfl⟩
  apply sub_le_iff_le_add.mpr
  unfold report optimise
  obtain ⟨j, _⟩ := E.labelsNonempty
  apply csSup_le ⟨_, Set.mem_range_self (E.R j)⟩
  rintro _ ⟨Q, rfl⟩
  obtain ⟨c, hc⟩ := small_weight E γ hM K Q
  refine (Finset.inf'_le (fun i => (A n γ).eval (E.R i) Q) (Finset.mem_univ c)).trans ?_
  refine (h (E.R c) Q n γ E.n_pos hγ).2.trans ?_
  have he : original n γ (E.R c) Q - (1 - E.alpha K c c) ≤ 1 / (n : ℝ) :=
    (leftEvent_weight (E.R c) Q ((n : ℝ) * γ - Real.log n) K c).trans hc
  exact (sub_le_iff_le_add'.mp he).trans (add_le_add (E.error_le_global K c) le_rfl)

end
end MinimaxTesting.Theorem4
