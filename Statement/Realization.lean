import Statement.FormalRules

/-! Range of the frozen minimax risk when sampling laws may vary with n and M. -/
open MeasureTheory
open scoped ENNReal Classical
namespace MinimaxTesting.Realization
noncomputable section
variable {n M : ℕ}

def uniform {X : Type*} [MeasurableSpace X] (hM : 2 ≤ M) : DecisionRule X M where
  weight _ _ := (M : ℝ)⁻¹
  measurable_weight _ := measurable_const
  nonnegative _ _ := by positivity
  sum_one _ := by
    have h : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [h]

theorem ceiling {X : Type*} [MeasurableSpace X] (E : Experiment X n M) :
    E.minimaxRisk ≤ 1 - (M : ℝ)⁻¹ := by
  refine (E.minimaxRisk_le_global (uniform E.M_ge_two)).trans ?_
  rw [E.globalError_eq, Finset.sup'_le_iff]
  intro c _
  simp [Experiment.alpha, uniform]

/-- A common outcome of probability t forces an error of at least t times
the random guessing error. -/
theorem common {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (E : Experiment X n M) (x : Sample X n) (t : ℝ)
    (h : ∀ c, (E.sampleLaw c).real {x} = t) :
    t * (1 - (M : ℝ)⁻¹) ≤ E.minimaxRisk := by
  apply le_csInf E.errors_nonempty
  rintro _ ⟨K,rfl⟩
  have hM := E.M_ge_two
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨c,_,hc⟩ := Finset.exists_le_of_sum_le E.labelsNonempty
    (f := fun i => K.weight i x) (g := fun _ => (M : ℝ)⁻¹)
    (by simp [K.sum_one, hm])
  refine le_trans ?_ (E.error_le_global K c)
  have hi := integral_mono (μ := E.sampleLaw c)
    ((integrable_const (1 - (M : ℝ)⁻¹)).indicator (measurableSet_singleton x))
    ((integrable_const (1 : ℝ)).sub (K.integrable_weight c _))
    (by
      intro y
      by_cases hy : y = x
      · subst y
        simp
        linarith
      · simp [hy, sub_nonneg.mpr (K.weight_le_one c y)])
  simp only [Pi.sub_apply] at hi
  rw [integral_indicator_const _ (measurableSet_singleton x), h c, smul_eq_mul,
    integral_sub (integrable_const _) (K.integrable_weight c _)] at hi
  simpa [Experiment.alpha] using hi

/-- For each cell (n,M), the blank probability is chosen independently. -/
def reveal (hn : 0 < n) (hm : 2 ≤ M) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Experiment ℕ n M where
  n_pos := hn
  M_ge_two := hm
  R c := ⟨ENNReal.ofReal q • Measure.dirac 0 +
    ENNReal.ofReal (1-q) • Measure.dirac (c.val+1), by
      constructor
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2), add_sub_cancel, ENNReal.ofReal_one]⟩

def decode (hm : 2 ≤ M) : DecisionRule (Sample ℕ n) M :=
  let select (x : Sample ℕ n) :=
    if h : ∃ c : Fin M, ∃ i, x i = c.val + 1 then h.choose else ⟨0, by omega⟩
  { weight := fun c x => if x = 0 then (M : ℝ)⁻¹ else if c = select x then 1 else 0
    measurable_weight := fun _ => measurable_of_countable _
    nonnegative := fun _ _ => by split <;> positivity
    sum_one := fun x => by
      have h : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hx : x = 0 <;> simp [hx,h] }

theorem reveal_risk (hn : 0 < n) (hm : 2 ≤ M) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (reveal hn hm q hq).minimaxRisk = q^n * (1 - (M : ℝ)⁻¹) := by
  let E := reveal hn hm q hq
  have blank (c : Fin M) : (E.sampleLaw c).real {0} = q^n := by
    rw [measureReal_def, Experiment.sampleLaw, Measure.pi_singleton]
    simp [E, reveal,
      smul_apply, ENNReal.toReal_ofReal hq.1]
  refine le_antisymm ((E.minimaxRisk_le_global (decode hm)).trans ?_) (common E 0 _ blank)
  rw [E.globalError_eq, Finset.sup'_le_iff]
  intro c _
  let s : Set (Sample ℕ n) := Set.univ.pi fun _ => {0, c.val+1}
  have hs : s ∈ ae (E.sampleLaw c) := by
    rw [mem_ae_iff_prob_eq_one (Set.to_countable s).measurableSet]
    have hq' : ENNReal.ofReal q + ENNReal.ofReal (1 - q) = 1 := by
      rw [← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2), add_sub_cancel, ENNReal.ofReal_one]
    unfold s
    rw [Experiment.sampleLaw, Measure.pi_pi]
    simp [E, reveal, smul_apply,
      hq']
  have he : (fun x => 1 - (decode hm).weight c x) =ᵐ[E.sampleLaw c]
      ({0} : Set (Sample ℕ n)).indicator (fun _ => 1 - (M : ℝ)⁻¹) := by
    filter_upwards [hs] with x hx
    by_cases hz : x = 0
    · simp [hz, decode]
    have hw : ∃ d : Fin M, ∃ i, x i = d.val + 1 := by
      refine ⟨c, ?_⟩
      by_contra! h
      exact hz (funext fun i => (hx i (Set.mem_univ i)).resolve_right (h i))
    have hch : c = hw.choose := by
      obtain ⟨i,hi⟩ := hw.choose_spec
      have h' : x i = 0 ∨ x i = c.val + 1 := hx i (Set.mem_univ i)
      apply Fin.ext
      omega
    simp [decode, hz, dite_eq_left hw, hch.symm]
  have hi := integral_congr_ae he
  rw [integral_sub (integrable_const _) ((decode hm).integrable_weight c _),
      integral_indicator_const _ (measurableSet_singleton _), blank, smul_eq_mul] at hi
  simpa [Experiment.alpha] using hi.le

theorem exact_range (hn : 0 < n) (hm : 2 ≤ M) (r : ℝ) :
    (∃ E : Experiment ℕ n M, E.minimaxRisk = r) ↔ r ∈ Set.Icc 0 (1 - (M : ℝ)⁻¹) := by
  constructor
  · rintro ⟨E,rfl⟩
    exact ⟨E.minimaxRisk_mem.1, ceiling E⟩
  · rintro ⟨hl,hu⟩
    have hM : 1 < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
    have h : 0 < 1 - (M : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hM)
    have ht := div_nonneg hl h.le
    let q := (r / (1 - (M : ℝ)⁻¹)) ^ ((n : ℝ)⁻¹)
    have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.rpow_nonneg ht _,
      Real.rpow_le_one ht ((div_le_one h).mpr hu) (by positivity)⟩
    refine ⟨reveal hn hm q hq, ?_⟩
    rw [reveal_risk, Real.rpow_inv_natCast_pow ht hn.ne', div_mul_cancel₀ _ h.ne']

open Filter Topology

abbrev Family := ∀ n M : ℕ, 0 < n → 2 ≤ M → Experiment ℕ n M

/-- The value at invalid indices only supplies a total function for convergence. -/
def risk (A : Family) (n M : ℕ) : ℝ :=
  if h : 0 < n ∧ 2 ≤ M then (A n M h.1 h.2).minimaxRisk else 0

def onPath (u : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (a : ℝ) : Prop :=
  Tendsto (fun n => u n (m n)) atTop (𝓝 a)

/-- One fixed array, chosen before the growth path, can reproduce all limits
of an arbitrary unit-interval table along every path with M tending to infinity. -/
theorem realize_paths (u : ℕ → ℕ → ℝ) (hu : ∀ n M, u n M ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A : Family, ∀ m : ℕ → ℕ, Tendsto m atTop atTop → ∀ a : ℝ,
      onPath (risk A) m a ↔ onPath u m a := by
  have he (n M : ℕ) (hn : 0 < n) (hm : 2 ≤ M) :
      ∃ E : Experiment ℕ n M, E.minimaxRisk = u n M * (1 - (M : ℝ)⁻¹) := by
    have hM : 1 < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
    have h : 0 ≤ 1 - (M : ℝ)⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hM).le
    exact (exact_range hn hm _).mpr ⟨mul_nonneg (hu n M).1 h,
      mul_le_of_le_one_left h (hu n M).2⟩
  choose A hA using he
  refine ⟨A, fun m hm a => ?_⟩
  have hv : Tendsto (fun n => 1 - (m n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm) :
        Tendsto (fun n => (m n : ℝ)⁻¹) atTop (𝓝 0))
  have hpath : (fun n => risk A n (m n)) =ᶠ[atTop]
      (fun n => u n (m n) * (1 - (m n : ℝ)⁻¹)) := by
    filter_upwards [eventually_gt_atTop 0, hm.eventually (eventually_ge_atTop 2)] with n hn hmn
    simp only [risk, dite_eq_left (And.intro hn hmn), hA]
  unfold onPath
  rw [tendsto_congr' hpath]
  constructor
  · intro hp
    have hh := hp.div hv one_ne_zero
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [hm.eventually (eventually_ge_atTop 2)] with n hmn
    have hM : 1 < (m n : ℝ) := by exact_mod_cast (show 1 < m n by omega)
    exact mul_div_cancel_right₀ _ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hM)).ne'
  · intro hp
    simpa only [mul_one] using hp.mul hv

/-- Both growth regimes simultaneously, with the same experiment for a shared cell. -/
theorem realize_rates (u : ℕ → ℕ → ℝ) (hu : ∀ n M, u n M ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A : Family, ∀ γ : ℝ, 0 < γ → ∀ a : ℝ,
      (onPath (risk A) (fun n => ⌈Real.exp (n * γ)⌉₊) a ↔
       onPath u (fun n => ⌈Real.exp (n * γ)⌉₊) a) ∧
      (onPath (risk A) (fun n => ⌈(n : ℝ) * γ⌉₊) a ↔
       onPath u (fun n => ⌈(n : ℝ) * γ⌉₊) a) := by
  obtain ⟨A,hA⟩ := realize_paths u hu
  refine ⟨A, fun γ hγ a => ?_⟩
  have h : Tendsto (fun n : ℕ => (n : ℝ) * γ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hγ
  exact ⟨hA _ (tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp h)) a,
    hA _ (tendsto_nat_ceil_atTop.comp h) a⟩

end
end MinimaxTesting.Realization
