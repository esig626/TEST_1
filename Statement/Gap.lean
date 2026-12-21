import Statement.GapEqual
import Statement.GapTests

/-! Two experiments with exactly equal full mixture bounds and different minimax success. -/

set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting.Gap

noncomputable section

variable {n M k : ℕ}

/-- A decoder of the group induces a label decoder. Give each label 1/k
of its group's probability and put any unused mass on a fixed label. -/
theorem lift_rule (hM : 2 ≤ M) (hk : 2 ≤ k) (g : Fin M → Fin k)
    (hg : ∀ i, (fiber g i).card ≤ k) (L : DecisionRule (Sample ℕ n) k) :
    ∃ K : DecisionRule (Sample ℕ n) M, ∀ c x, L.weight (g c) x / k ≤ K.weight c x := by
  let f (c : Fin M) (x : Sample ℕ n) := L.weight (g c) x / k
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hf (c : Fin M) (x : Sample ℕ n) : 0 ≤ f c x := div_nonneg
    (L.nonnegative (g c) x) hp.le
  let s (x : Sample ℕ n) := ∑ c, f c x
  have hs (x : Sample ℕ n) : s x ≤ 1 := by
    unfold s
    rw [← sum_fibers g]
    refine le_trans ?_ (L.sum_one x).le
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      _ = ∑ _ ∈ fiber g i, L.weight i x / k := by
        apply Finset.sum_congr rfl
        intro c hc
        unfold f
        rw [(Finset.mem_filter.mp hc).2]
      _ = (fiber g i).card * (L.weight i x / (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (L.weight i x / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hg i) (div_nonneg (L.nonnegative i x) hp.le)
      _ = _ := mul_div_cancel₀ _ hp.ne'
  let d : Fin M := ⟨0, by omega⟩
  let t (c : Fin M) (x : Sample ℕ n) := if c = d then 1 - s x else 0
  have ht (c : Fin M) (x : Sample ℕ n) : 0 ≤ t c x := by
    unfold t
    split
    · exact sub_nonneg.mpr (hs x)
    · exact le_rfl
  refine ⟨⟨fun c x => f c x + t c x, fun _ => measurable_of_countable _,
    fun c x => add_nonneg (hf c x) (ht c x), fun x => ?_⟩, fun c x =>
      le_add_of_nonneg_right (ht c x)⟩
  simp [Finset.sum_add_distrib, t, s]

theorem high_success (E : Experiment ℕ n k) (hM : 2 ≤ M) (g : Fin M → Fin k)
    (hg : ∀ i, (fiber g i).card ≤ k) (hE : E.minimaxRisk = 0) :
    (k : ℝ)⁻¹ ≤ 1 - (grouped E hM g).minimaxRisk := by
  let F := grouped E hM g
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by have := E.M_ge_two; omega)
  rw [← one_div, div_le_iff₀ hp, ← sub_nonpos, ← hE]
  apply le_csInf E.errors_nonempty
  rintro _ ⟨L, rfl⟩
  obtain ⟨K, hK⟩ := lift_rule hM E.M_ge_two g hg L
  have h : F.globalError K ≤ 1 - ((1 - E.globalError L) / k) := by
    rw [Experiment.globalError_eq, Finset.sup'_le_iff]
    intro c _
    apply sub_le_sub_left
    calc
      _ ≤ E.alpha L (g c) (g c) / k := div_le_div_of_nonneg_right
        (sub_le_comm.mp (E.error_le_global L (g c))) hp.le
      _ = ∫ x, L.weight (g c) x / k ∂(E.sampleLaw (g c)) := by
        rw [integral_div, Experiment.alpha]
      _ ≤ F.alpha K c c :=
        integral_mono ((L.integrable_weight (g c) _).div_const _)
          (K.integrable_weight c _) (hK c)
  have h' := (div_le_iff₀ hp).mp (le_sub_comm.mp ((F.minimaxRisk_le_global K).trans h))
  change 1 - (1 - F.minimaxRisk) * k ≤ _
  linarith

/-- Pointwise certificates for two experiments on the same label set. -/
def Matched (E F : Experiment ℕ n M) : Prop :=
  1 - E.mixtureConverse = (size M : ℝ)⁻¹ ∧
  E.mixtureConverse = F.mixtureConverse ∧
  (M : ℝ)⁻¹ ≤ 1 - E.minimaxRisk ∧
  1 - E.minimaxRisk ≤ 2 / M ∧
  1 - E.mixtureConverse ≤ Real.sqrt (2 / M) ∧
  1 - F.minimaxRisk = (size M : ℝ)⁻¹

theorem matched (hn : 0 < n) (hM : 2 ≤ M) :
    ∃ E F : Experiment ℕ n M, Matched E F := by
  let k := size M
  obtain ⟨hk, hkM, hMk⟩ := size_bounds hM
  let g := group hk hMk
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by exact hk)
  have ht : 0 ≤ 1 - (k : ℝ)⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hk').le
  let q := (1 - (k : ℝ)⁻¹) ^ ((n : ℝ)⁻¹)
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.rpow_nonneg ht _,
    Real.rpow_le_one ht (sub_le_self _ (by positivity)) (by positivity)⟩
  have hqn : q ^ n = 1 - (k : ℝ)⁻¹ := Real.rpow_inv_natCast_pow ht hn.ne'
  let A := Realization.reveal hn hk q hq
  let B := Realization.reveal hn hk 0 ⟨le_rfl, zero_le_one⟩
  let E := grouped A hM g
  let F := grouped B hM g
  have hb : B.minimaxRisk = 0 := by
    rw [Realization.reveal_risk, zero_pow hn.ne', zero_mul]
  have hm : 1 - E.mixtureConverse = (k : ℝ)⁻¹ :=
    (group_upper A hk hM hkM hMk).antisymm
      (mixture_lower hn hk hM q hq hqn g (fiber_card hk hMk))
  have hl : 1 - E.minimaxRisk ≤ 2 / M := low_success A hM g
    (fun i => (blank_prob hn hk q hq i).trans hqn)
  have hf := high_success B hM g (fiber_card hk hMk) hb
  have hf' : 1 - F.mixtureConverse ≤ (k : ℝ)⁻¹ := group_upper B hk hM hkM hMk
  have hfc : 1 - F.minimaxRisk ≤ 1 - F.mixtureConverse := sub_le_sub_left F.converse _
  refine ⟨E, F, hm, ?_, ?_, hl, ?_, (hfc.trans hf').antisymm hf⟩
  · have he := hf'.antisymm (hf.trans hfc)
    linarith
  · exact le_sub_comm.mp (Realization.ceiling E)
  · exact (sub_le_comm.mp E.accuracy).trans (Real.sqrt_le_sqrt hl)

end

end MinimaxTesting.Gap
