import Statement

/-!
A single simultaneous confidence event for the countable array of admissible
experiments. The joint probability law may couple the cells arbitrarily.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
namespace MinimaxTesting.AllCells
noncomputable section
universe v

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A telescoping upper bound on a countable union, valid even for outer probabilities. -/
private theorem telescope {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a)
    (F : ℕ → Set Ω) (h : ∀ k ≥ d, P.real (F k) ≤ a / k / ((k:ℝ) + 1)) :
    P.real {ω | ∃ k ≥ d, ω ∈ F k} ≤ a / d := by
  have hs (j : ℕ) : (∑ i ∈ Finset.range j, P.real (F (d+i))) ≤
      a / d - a / ((d:ℝ) + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hj := h (d+j) (Nat.le_add_right _ _)
      rw [Nat.cast_add] at hj
      refine (add_le_add ih hj).trans_eq ?_
      have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
      field_simp
      ring
  have hu : P {ω | ∃ k ≥ d, ω ∈ F k} ≤ ENNReal.ofReal (a / d) := by
    have sub : {ω | ∃ k ≥ d, ω ∈ F k} ⊆ ⋃ i, F (d+i) := by
      rintro ω ⟨k,hk,hw⟩
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
      exact Set.mem_iUnion.mpr ⟨i,hw⟩
    refine ((measure_mono sub).trans (measure_iUnion_le _)).trans ?_
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun j => ?_
    have hle := (hs j).trans (sub_le_self _ (by positivity))
    have ho := ENNReal.ofReal_le_ofReal hle
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at ho
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using ho
  simpa only [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ a / d by positivity)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hu

/-- The confidence parameter supplied to a cell with failure probability at most 2/K. -/
def budget (L n M : ℕ) := 2 * L * n * (n+1) * M * (M+1)

theorem budget_pos {L n M : ℕ} (hL : 0 < L) (hn : 0 < n) (hM : 2 ≤ M) :
    0 < budget L n M := by
  have : 0 < M := by omega
  unfold budget
  positivity

variable {L : ℕ} {F : ℕ → ℕ → Set Ω}

/-- A quantitative tail bound with independently chosen lower cutoffs. -/
theorem tail {d e : ℕ} (hL : 0 < L) (hd : 0 < d) (he : 2 ≤ e)
    (h : ∀ n M, 0 < n → 2 ≤ M → P.real (F n M) ≤ 2 / (budget L n M : ℝ)) :
    P.real {ω | ∃ n ≥ d, ∃ M ≥ e, ω ∈ F n M} ≤ 1 / L / e / d := by
  have he' : 0 < e := by omega
  refine telescope hd (a := 1 / L / e) (by positivity)
    (fun n => {ω | ∃ M ≥ e, ω ∈ F n M}) ?_
  intro n hn
  have hn' := hd.trans_le hn
  rw [show (1:ℝ) / L / e / n / ((n:ℝ)+1) = 1 / L / n / ((n:ℝ)+1) / e by
    simp only [div_eq_mul_inv]
    ring]
  refine telescope he' (by positivity) (F n) ?_
  intro M hM
  refine (h n M hn' (he.trans hM)).trans_eq ?_
  have hm := he'.trans_le hM
  simp only [budget, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  field_simp

/-- A measurable success event even when measurability of the failures is unknown. -/
theorem simultaneous (hL : 0 < L)
    (h : ∀ n M, 0 < n → 2 ≤ M → P.real (F n M) ≤ 2 / (budget L n M : ℝ)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - 1 / (2 * (L : ℝ)) ≤ P.real G ∧
      ∀ ω ∈ G, ∀ n M, 0 < n → 2 ≤ M → ω ∉ F n M := by
  let B := {ω | ∃ n ≥ 1, ∃ M ≥ 2, ω ∈ F n M}
  have hm := measurableSet_toMeasurable P B
  refine ⟨(toMeasurable P B)ᶜ, hm.compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hm, measureReal_def, measure_toMeasurable]
    apply sub_le_sub_left
    have ht := tail hL (by decide : 0 < 1) (le_refl 2) h
    refine ht.trans_eq ?_
    simp only [Nat.cast_ofNat, Nat.cast_one, div_one]
    ring
  · intro ω hω n M hn hM hbad
    exact hω (subset_toMeasurable P B ⟨n,hn,M,hM,hbad⟩)

/-- Almost surely the successful sample sizes eventually include every row,
uniformly over all label counts. -/
theorem eventually_all (hL : 0 < L)
    (h : ∀ n M, 0 < n → 2 ≤ M → P.real (F n M) ≤ 2 / (budget L n M : ℝ)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ M ≥ 2, ω ∉ F n M := by
  have ht : Tendsto (fun d : ℕ => (1 : ℝ) / L / (↑(2:ℕ) : ℝ) / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_) measureReal_nonneg
  filter_upwards [eventually_gt_atTop 0] with d hd
  refine (measureReal_mono ?_).trans (tail hL hd (le_refl 2) h)
  intro ω hω
  by_contra hn
  apply hω
  exact eventually_atTop.mpr ⟨d,fun n hnd M hM hf => hn ⟨n,hnd,M,hM,hf⟩⟩

/-- Joint probability statement for a given coupling. -/
theorem confidence (hL : 0 < L)
    (h : ∀ n M, 0 < n → 2 ≤ M → P.real (F n M) ≤ 2 / (budget L n M : ℝ)) :
    (∀ n M, 0 < n → 2 ≤ M → 0 < budget L n M) ∧
    (∀ d e : ℕ, 0 < d → 2 ≤ e →
      P.real {ω | ∃ n ≥ d, ∃ M ≥ e, ω ∈ F n M} ≤ 1 / L / e / d) ∧
    (∃ G : Set Ω, MeasurableSet G ∧ 1 - 1 / (2 * (L : ℝ)) ≤ P.real G ∧
      ∀ ω ∈ G, ∀ n M, 0 < n → 2 ≤ M → ω ∉ F n M) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ M ≥ 2, ω ∉ F n M) :=
  ⟨fun _ _ hn hM => budget_pos hL hn hM, fun _ _ hd he => tail hL hd he h,
    simultaneous hL h, eventually_all hL h⟩

end
end MinimaxTesting.AllCells
