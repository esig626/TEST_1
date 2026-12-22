import Statement.Theorem4.Target

/-! A countable cover argument for exact adaptive integral replies. -/
set_option autoImplicit false

open scoped Classical ENNReal
open Set

namespace MinimaxTesting.Theorem4.Matching
noncomputable section

def mix (w : ℝ) (x y : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (1-w) * x + ENNReal.ofReal w * y

private theorem real_hit (x y d : ℝ) (hd : 0 < d) (hne : x ≠ y) :
    ∃ q : ℚ, ∃ w ∈ Icc d (2*d), (1-w)*x + w*y = q := by
  let f (w : ℝ) := (1-w)*x + w*y
  have hc : ContinuousOn f (Icc d (2*d)) := by unfold f; fun_prop
  have h : d ≤ 2*d := by linarith
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hf : f d < f (2*d) := by
      unfold f
      nlinarith [mul_pos hd (sub_pos.mpr hxy)]
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hf
    exact ⟨q, intermediate_value_Icc h hc ⟨hq.le,hq'.le⟩⟩
  · have hf : f (2*d) < f d := by
      unfold f
      nlinarith [mul_pos hd (sub_pos.mpr hyx)]
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hf
    exact ⟨q, intermediate_value_Icc' h hc ⟨hq.le,hq'.le⟩⟩

private def replies (y : ℝ≥0∞) : Set ℝ≥0∞ :=
  insert ∞ (insert y (range fun q : ℚ => ENNReal.ofReal q))

private theorem hit (x y : ℝ≥0∞) (d : ℝ) (hd : 0 < d) (hu : 2*d < 1) :
    ∃ b ∈ replies y, ∃ w ∈ Icc d (2*d), mix w x y = b := by
  have hm : d ∈ Icc d (2*d) := ⟨le_rfl, by linarith⟩
  by_cases hx : x = ∞
  · refine ⟨∞, mem_insert _ _, d, hm, ?_⟩
    have hp : 0 < ENNReal.ofReal (1-d) := ENNReal.ofReal_pos.mpr (by linarith)
    simp [mix, hx, ENNReal.mul_top hp.ne']
  by_cases hy : y = ∞
  · refine ⟨∞, mem_insert _ _, d, hm, ?_⟩
    have hp := ENNReal.ofReal_pos.mpr hd
    simp [mix, hy, ENNReal.mul_top hp.ne']
  have hf (w : ℝ) (hw : w ∈ Icc d (2*d)) :
      mix w x y = ENNReal.ofReal ((1-w)*x.toReal + w*y.toReal) := by
    have hw0 := hd.le.trans hw.1
    have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr (hw.2.trans hu.le)
    rw [ENNReal.ofReal_add (mul_nonneg hw1 ENNReal.toReal_nonneg)
        (mul_nonneg hw0 ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hw1, ENNReal.ofReal_mul hw0, ENNReal.ofReal_toReal hx,
      ENNReal.ofReal_toReal hy]
    rfl
  by_cases he : x.toReal = y.toReal
  · refine ⟨y, by simp [replies], d, hm, ?_⟩
    rw [hf d hm, he, show (1-d)*y.toReal + d*y.toReal = y.toReal by ring,
      ENNReal.ofReal_toReal hy]
  obtain ⟨q,w,hw,heq⟩ := real_hit _ _ d hd he
  refine ⟨ENNReal.ofReal q, ?_, w, hw, ?_⟩
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self (f := fun r : ℚ => ENNReal.ofReal r) q))
  · rw [hf w hw, heq]

/-- Use one common pivot to freeze one integral on an uncountable subfamily.
The integrals need not be finite or measurable in the parameter. -/
theorem freeze {α : Type*} {S : Set α} (hS : ¬ S.Countable)
    (H : α → ℝ≥0∞) {d : ℝ} (hd : 0 < d) (hu : 2*d < 1) :
    ∃ s ∈ S, ∃ T ⊆ S, ¬ T.Countable ∧ ∃ b : ℝ≥0∞, ∀ t ∈ T,
      ∃ w ∈ Icc d (2*d), mix w (H t) (H s) = b := by
  obtain ⟨s,hs⟩ := Set.ne_empty_iff_nonempty.mp (show S ≠ ∅ from
    fun he => hS (he.symm ▸ Set.countable_empty))
  let A (b : ℝ≥0∞) := {t ∈ S | ∃ w ∈ Icc d (2*d), mix w (H t) (H s) = b}
  have hc : (replies (H s)).Countable :=
    ((countable_range _).insert _).insert _
  have h : ∃ b, ¬ (A b).Countable := by
    by_contra! hn
    apply hS
    refine (hc.biUnion (fun b _ => hn b)).mono ?_
    intro t ht
    obtain ⟨b,hb,hw⟩ := hit (H t) (H s) d hd hu
    exact mem_iUnion₂.mpr ⟨b,hb,ht,hw⟩
  obtain ⟨b,hb⟩ := h
  exact ⟨s,hs,A b,fun _ ht => ht.1,hb,b,fun _ ht => ht.2⟩

end
end MinimaxTesting.Theorem4.Matching
