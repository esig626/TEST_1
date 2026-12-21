import Statement.GapGroups

/-! Equal labels force an upper bound on the success allowed by the full mixture. -/

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace MinimaxTesting.Gap

noncomputable section

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {n M k : ℕ}

theorem renyi_same (P : Measure Ω) [IsProbabilityMeasure P] (a : Set.Ioi (1 : ℝ)) :
    renyi a P P = 0 := by
  have hi : (∫⁻ x, (P.rnDeriv P x) ^ a.val ∂P) = 1 := by
    calc
      _ = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [Measure.rnDeriv_self P] with x hx
        rw [hx, ENNReal.one_rpow]
      _ = _ := by simp
  rw [renyi, ite_eq_left Measure.AbsolutelyContinuous.rfl, hi, ENNReal.log_one, mul_zero]

theorem contribution_nonneg (P Q : Measure Ω) {ε : ℝ} (he : ε ≤ 1) (a : Set.Ioi (1 : ℝ)) :
    0 ≤ contribution ε P Q a := by
  apply le_trans _ (le_max_left _ _)
  exact mul_nonneg (EReal.coe_nonneg.mpr (Real.rpow_nonneg (sub_nonneg.mpr he) _))
    (EReal.coe_ennreal_nonneg _)

/-- For a block of identical laws the single concentrated mixture gives a constraint
for every conjugate exponent p > 1. -/
theorem block_constraint (E : Experiment Ω n M) (S : Finset (Fin M)) (d : Fin M)
    (heq : ∀ c ∈ S, E.sampleLaw c = E.sampleLaw d) {ε : ℝ} (he : ε ∈ E.admissible)
    {p : ℝ} (hp : 1 < p) :
    (S.card : ℝ) * (1 - ε) ^ p ≤ 1 := by
  let w : Weights M :=
    ⟨fun c => if c = d then 1 else 0, fun _ => by split <;> simp, by simp⟩
  have hQ : E.mixture w = E.sampleLaw d := by
    simp [Experiment.mixture, w, apply_ite ENNReal.ofReal, ite_smul]
  have hpq := Real.HolderConjugate.conjExponent hp
  let a : Set.Ioi (1 : ℝ) := ⟨Real.conjExponent p, hpq.symm.lt⟩
  have hp' : a.val / (a.val - 1) = p := hpq.symm.conjugate_eq.symm
  let f (c : Fin M) := ⨆ b : Set.Ioi (1 : ℝ), contribution ε (E.sampleLaw c) (E.mixture w) b
  have h0 (c : Fin M) : 0 ≤ f c :=
    (contribution_nonneg _ _ he.1.2 a).trans (le_iSup _ a)
  have hle (c : Fin M) (hc : c ∈ S) : (↑((1 - ε) ^ p) : EReal) ≤ f c := by
    apply le_trans _ (le_iSup _ a)
    rw [heq c hc, hQ]
    apply le_trans _ (le_max_left _ _)
    rw [renyi_same, neg_zero, EReal.exp_zero, EReal.coe_ennreal_one, mul_one, hp']
  have : (∑ _ ∈ S, (1 - ε) ^ p) ≤ 1 := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_finsetSum, EReal.coe_one]
    calc
      _ ≤ ∑ c ∈ S, f c := Finset.sum_le_sum hle
      _ ≤ ∑ c, f c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun c _ _ => h0 c
      _ ≤ 1 := (le_iSup _ w).trans he.2
  simpa only [Finset.sum_const, nsmul_eq_mul] using this

theorem block_upper (E : Experiment Ω n M) (S : Finset (Fin M)) (d : Fin M)
    (heq : ∀ c ∈ S, E.sampleLaw c = E.sampleLaw d) (hS : S.Nonempty) :
    1 - E.mixtureConverse ≤ (S.card : ℝ)⁻¹ := by
  rw [sub_le_comm]
  apply le_csInf (s := E.admissible) ⟨1, E.one_admissible⟩
  intro ε he
  have hs : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hc : ContinuousAt (fun p : ℝ => (S.card : ℝ) * (1 - ε) ^ p) 1 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow' one_ne_zero)
  have h : (S.card : ℝ) * (1 - ε) ^ (1 : ℝ) ≤ 1 :=
    le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 1))
      (eventually_mem_nhdsWithin.mono fun _ hp => block_constraint E S d heq he hp)
  rw [Real.rpow_one, mul_comm] at h
  rw [sub_le_comm, ← one_div]
  exact (le_div_iff₀ hs).mpr h

theorem group_upper (E : Experiment ℕ n k) (hk : 2 ≤ k) (hM : 2 ≤ M) (hkM : k ≤ M)
    (hMk : M ≤ k * k) :
    1 - (grouped E hM (group hk hMk)).mixtureConverse ≤ (k : ℝ)⁻¹ := by
  let g := group hk hMk
  let S := fiber g ⟨0, by omega⟩
  have hcard : S.card = k := first_fiber hk hkM hMk
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨d, hd⟩ := hs
  have heq (c : Fin M) (hc : c ∈ S) :
      (grouped E hM g).sampleLaw c = (grouped E hM g).sampleLaw d := by
    change E.sampleLaw (g c) = E.sampleLaw (g d)
    rw [(Finset.mem_filter.mp hc).2, (Finset.mem_filter.mp hd).2]
  have h := block_upper (grouped E hM g) S d heq ⟨d, hd⟩
  rw [hcard] at h
  exact h

end

end MinimaxTesting.Gap
