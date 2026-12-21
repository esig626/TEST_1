import Statement.GapGroups

/-! A separate binary test per label certifies feasibility for every order and direction. -/

set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting.Gap

noncomputable section

variable {n M k : ℕ}

def test (i : Fin k) : DecisionRule (Sample ℕ n) 2 where
  weight d x := if d = (if ∃ j, x j = i.val + 1 then (0 : Fin 2) else 1) then 1 else 0
  measurable_weight _ := measurable_of_countable _
  nonnegative _ _ := by split_ifs <;> simp
  sum_one _ := by simp

theorem blank_prob (hn : 0 < n) (hk : 2 ≤ k) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin k) : ((Realization.reveal hn hk q hq).sampleLaw i).real {0} = q ^ n := by
  rw [measureReal_def, Experiment.sampleLaw, Measure.pi_singleton]
  simp [Realization.reveal, smul_apply, ENNReal.toReal_ofReal hq.1]

theorem test_prob (hn : 0 < n) (hk : 2 ≤ k) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (i j : Fin k) :
    (∫ x, (test j).weight 0 x ∂((Realization.reveal hn hk q hq).sampleLaw i)) =
      if j = i then 1 - q^n else 0 := by
  let E := Realization.reveal hn hk q hq
  let s : Set (Sample ℕ n) := Set.univ.pi fun _ => {0, i.val+1}
  have hs : s ∈ ae (E.sampleLaw i) := by
    rw [mem_ae_iff_prob_eq_one (Set.to_countable s).measurableSet]
    have hq' : ENNReal.ofReal q + ENNReal.ofReal (1 - q) = 1 := by
      rw [← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2), add_sub_cancel, ENNReal.ofReal_one]
    unfold s
    rw [Experiment.sampleLaw, Measure.pi_pi]
    simp [E, Realization.reveal, smul_apply, hq']
  by_cases hij : j = i
  · subst j
    have he : (test i).weight 0 =ᵐ[E.sampleLaw i]
        fun x => 1 - ({0} : Set (Sample ℕ n)).indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [hs] with x hx
      by_cases hz : x = 0
      · simp [test, hz]
      have hw : ∃ l, x l = i.val + 1 := by
        by_contra! h
        exact hz (funext fun l => (hx l (Set.mem_univ l)).resolve_right (h l))
      simp [test, hw, hz]
    rw [integral_congr_ae he, integral_sub (integrable_const _)
      ((integrable_const _).indicator (measurableSet_singleton _)),
      integral_indicator_const _ (measurableSet_singleton _)]
    simp [E, blank_prob]
  · rw [ite_eq_right hij]
    apply integral_eq_const
    filter_upwards [hs] with x hx
    have h : ¬ ∃ l, x l = j.val + 1 := by
      rintro ⟨l, hl⟩
      have hx' : x l = 0 ∨ x l = i.val + 1 := hx l (Set.mem_univ l)
      exact hij (Fin.ext (by omega))
    simp [test, h]

theorem sum_test_prob (hn : 0 < n) (hk : 2 ≤ k) (hM : 2 ≤ M)
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : q ^ n = 1 - (k : ℝ)⁻¹)
    (g : Fin M → Fin k) (hg : ∀ i, (fiber g i).card ≤ k) (w : Weights M) :
    let E := grouped (Realization.reveal hn hk q hq) hM g
    (∑ c, ∫ x, (test (g c)).weight 0 x ∂(E.mixture w)) ≤ 1 := by
  let E := grouped (Realization.reveal hn hk q hq) hM g
  have hprob (c : Fin M) :
      (∫ x, (test (g c)).weight 0 x ∂(E.mixture w)) =
        ∑ d, w.val d * (if g c = g d then (k : ℝ)⁻¹ else 0) := by
    rw [Experiment.mixture, integral_finsetSum_measure]
    · apply Finset.sum_congr rfl
      intro d _
      rw [integral_smul_measure, ENNReal.toReal_ofReal (w.nonnegative d), smul_eq_mul]
      change w.val d * (∫ x, (test (g c)).weight 0 x
        ∂((Realization.reveal hn hk q hq).sampleLaw (g d))) = _
      rw [test_prob, ht, sub_sub_cancel]
    · exact fun d _ => ((test (g c)).integrable_weight 0 (E.sampleLaw d)).smul_measure
        ENNReal.ofReal_ne_top
  change (∑ c, ∫ x, (test (g c)).weight 0 x ∂(E.mixture w)) ≤ 1
  simp_rw [hprob]
  rw [Finset.sum_comm]
  refine le_trans ?_ w.sum_one.le
  apply Finset.sum_le_sum
  intro d _
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  apply mul_le_of_le_one_right (w.nonnegative d)
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hcard : ((fiber g (g d)).card : ℝ) ≤ k := by exact_mod_cast hg (g d)
  rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  exact (div_le_one hp).mpr hcard

theorem mixture_lower (hn : 0 < n) (hk : 2 ≤ k) (hM : 2 ≤ M)
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : q ^ n = 1 - (k : ℝ)⁻¹)
    (g : Fin M → Fin k) (hg : ∀ i, (fiber g i).card ≤ k) :
    let E := grouped (Realization.reveal hn hk q hq) hM g
    (k : ℝ)⁻¹ ≤ 1 - E.mixtureConverse := by
  let E := grouped (Realization.reveal hn hk q hq) hM g
  change (k : ℝ)⁻¹ ≤ 1 - E.mixtureConverse
  rw [le_sub_comm]
  apply E.mixtureConverse_le
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have he : 1 - (k : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hk'), sub_le_self _ (by positivity)⟩
  refine ⟨he, iSup_le fun w => ?_⟩
  calc
    _ ≤ ∑ c, (↑(∫ x, (test (g c)).weight 0 x ∂(E.mixture w)) : EReal) := by
      refine Finset.sum_le_sum fun c _ => iSup_le fun a => ?_
      apply (test (g c)).contribution_le 0 _ _ he _ a
      change 1 - (∫ x, (test (g c)).weight 0 x
        ∂((Realization.reveal hn hk q hq).sampleLaw (g c))) ≤ _
      rw [test_prob, ite_eq_left rfl, ht, sub_sub_cancel]
    _ ≤ 1 := by
      rw [← EReal.coe_finsetSum, ← EReal.coe_one, EReal.coe_le_coe_iff]
      exact sum_test_prob hn hk hM q hq ht g hg w

end

end MinimaxTesting.Gap
