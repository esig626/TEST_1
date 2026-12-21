import Statement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Finite support reduction for linear observations of an unknown probability. -/

set_option autoImplicit false
open Finset

namespace MinimaxTesting.Reliability
noncomputable section

variable {d k : ℕ}

/-- Eliminate one coefficient in a dependent conic combination. -/
private theorem reduce_one (s : Finset (Fin d)) (x : Fin d → Fin k → ℝ)
    (w : Fin d → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : k < s.card) :
    ∃ (i : Fin d) (v : Fin d → ℝ), i ∈ s ∧ (∀ j ∈ s.erase i, 0 ≤ v j) ∧
      (∑ j ∈ s.erase i, v j • x j) = ∑ j ∈ s, w j • x j := by
  have hd : ¬ LinearIndepOn ℝ x s := by
    intro h
    unfold LinearIndepOn at h
    have hc := h.fintype_card_le_finrank
    simp only [Module.finrank_pi, Fintype.card_fin] at hc
    change Fintype.card s ≤ k at hc
    rw [Fintype.card_coe] at hc
    exact hs.not_ge hc
  obtain ⟨f, hf, i, hi, hfi⟩ := not_linearIndepOn_finset_iff.mp hd
  have hex : ∃ g : Fin d → ℝ, (∑ j ∈ s, g j • x j) = 0 ∧ 0 < g i := by
    rcases lt_or_gt_of_ne hfi with h|h
    · exact ⟨fun j => - f j, by simp only [neg_smul, sum_neg_distrib, hf, neg_zero], neg_pos.mpr h⟩
    · exact ⟨f, hf, h⟩
  obtain ⟨g, hg, hgi⟩ := hex
  let t := s.filter (fun j => 0 < g j)
  have ht : t.Nonempty := ⟨i, mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨m, hm, hmin⟩ := exists_min_image t (fun j => w j / g j) ht
  obtain ⟨hms, hgm⟩ := mem_filter.mp hm
  let a := w m / g m
  have ha : 0 ≤ a := div_nonneg (hw m hms) hgm.le
  let v j := w j - a * g j
  have hvm : v m = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hgm.ne').symm
  refine ⟨m, v, hms, ?_, ?_⟩
  · intro j hj
    have hjs := (mem_erase.mp hj).2
    apply sub_nonneg.mpr
    by_cases hp : 0 < g j
    · exact (le_div_iff₀ hp).mp (hmin j (mem_filter.mpr ⟨hjs,hp⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hp)).trans (hw j hjs)
  · rw [sum_erase _ (by rw [hvm, zero_smul])]
    simp only [v, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hg, smul_zero, sub_zero]

private theorem reduce_support (s : Finset (Fin d)) (x : Fin d → Fin k → ℝ)
    (w : Fin d → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ (t : Finset (Fin d)) (v : Fin d → ℝ), t.card ≤ k ∧
      (∀ i ∈ t, 0 ≤ v i) ∧ (∑ i ∈ t, v i • x i) = ∑ i ∈ s, w i • x i := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases h : s.card ≤ k
    · exact ⟨s, w, h, hw, rfl⟩
    obtain ⟨i, v, hi, hv, he⟩ := reduce_one s x w hw (lt_of_not_ge h)
    obtain ⟨t, u, ht, hu, he'⟩ := ih _ (erase_ssubset hi) v hv
    exact ⟨t, u, ht, hu, he'.trans he⟩

/-- Keep all k expectations and normalization, using at most k+1 atoms. -/
theorem sparse (w : Weights d) (q : Fin k → Fin d → ℝ) :
    ∃ (v : Weights d) (t : Finset (Fin d)), t.card ≤ k + 1 ∧
      (∀ i, i ∉ t → v.val i = 0) ∧
      ∀ j, (∑ i, v.val i * q j i) = ∑ i, w.val i * q j i := by
  let x (i : Fin d) : Fin (k+1) → ℝ := Fin.cons 1 (fun j => q j i)
  obtain ⟨t, a, ht, ha, he⟩ := reduce_support univ x w.val (fun i _ => w.nonnegative i)
  let b (i : Fin d) := if i ∈ t then a i else 0
  have hsum (j : Fin (k+1)) : (∑ i, b i * x i j) = ∑ i, w.val i * x i j := by
    have hj := congrFun he j
    rw [Finset.sum_apply, Finset.sum_apply] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    have hf : univ.filter (fun i => i ∈ t) = t := by ext; simp
    simpa only [b, ite_mul, zero_mul, ← sum_filter, hf] using hj
  have hb : (∑ i, b i) = 1 := by
    simpa [x,w.sum_one] using hsum 0
  have hn (i : Fin d) : 0 ≤ b i := by
    unfold b
    split
    · exact ha i ‹_›
    · exact le_rfl
  refine ⟨⟨b, hn, hb⟩, t, ht, fun i hi => ite_eq_right hi, fun j => ?_⟩
  simpa [x] using hsum j.succ

end
end MinimaxTesting.Reliability
