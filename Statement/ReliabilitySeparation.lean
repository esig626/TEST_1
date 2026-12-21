import Statement
import Statement.ReliabilityCost
import Statement.ReliabilitySparse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Linear observations of an unknown mixing distribution need not control
the expected minimum of two independent draws from the reliability levels. -/

set_option autoImplicit false
open Finset

namespace MinimaxTesting.Reliability
noncomputable section

variable {d k : ℕ}

private theorem sparse_lower (z : Fin d → ℝ) (v : Weights d)
    (s : Finset (Fin d)) (hs : s.card ≤ k) (hv : ∀ i, i ∉ s → v.val i = 0) :
    (∑ i, v.val i * z i)^2 ≤ (k : ℝ) * cost (fun i => z i ^ 2) v := by
  have he : (∑ i, v.val i * z i) = ∑ i ∈ s, v.val i * z i := by
    symm
    apply sum_subset (subset_univ _)
    exact fun i _ hi => by rw [hv i hi, zero_mul]
  have hc : (s.card : ℝ) ≤ k := by exact_mod_cast hs
  have hd : (∑ i ∈ s, (v.val i * z i)^2) ≤ cost (fun i => z i ^ 2) v := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => sq_nonneg (v.val i * z i))) ?_
    apply sum_le_sum
    intro i _
    refine le_trans ?_ (single_le_sum
      (f := fun j => v.val i * v.val j * min (z i ^ 2) (z j ^ 2))
      (fun j _ => mul_nonneg (mul_nonneg (v.nonnegative i) (v.nonnegative j))
        (le_min (sq_nonneg _) (sq_nonneg _))) (mem_univ i))
    rw [min_self, mul_pow, ← sq]
  rw [he]
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => v.val i * z i)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul hc hd (sum_nonneg (fun i _ => sq_nonneg _)) (Nat.cast_nonneg _))

private theorem cross_term {u v t Z : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    (hZ : 0 < Z) (h : u * t ≤ v) :
    (u / Z) * (v / Z) * min ((u⁻¹)^2) ((v⁻¹)^2) ≤ (1 / t) * (1 / Z)^2 := by
  calc
    _ ≤ (u / Z) * (v / Z) * (v⁻¹)^2 := mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mul_nonneg (div_nonneg hu.le hZ.le) (div_nonneg hv.le hZ.le))
    _ ≤ _ := by field_simp; exact h

private theorem dense_upper (t : Fin d → ℝ) (ht : ∀ i, 0 < t i)
    (hsep : ∀ i j, i < j → t i * ((d : ℝ) + 2) ≤ t j)
    (w : Weights d) {Z : ℝ} (hZ : 0 < Z) (hw : ∀ i, w.val i = t i / Z) :
    cost (fun i => (t i)⁻¹ ^ 2) w ≤ (d : ℝ) * (2 * (1 / Z)^2) := by
  let A := (1 / Z)^2
  let B := (1 / ((d : ℝ) + 2)) * A
  have h0 : 0 < (d : ℝ) + 2 := by positivity
  have hB : 0 ≤ B := mul_nonneg (by positivity) (sq_nonneg _)
  have hB' : (d : ℝ) * B ≤ A := by
    unfold B
    rw [← mul_assoc, ← div_eq_mul_one_div]
    exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one h0).mpr (by linarith))
  have hterm (i j : Fin d) :
      w.val i * w.val j * min ((t i)⁻¹ ^ 2) ((t j)⁻¹ ^ 2) ≤
        (if j = i then A else 0) + B := by
    rw [hw i, hw j]
    rcases lt_trichotomy i j with h|h|h
    · rw [ite_eq_right h.ne', zero_add]
      exact cross_term (ht i) (ht j) h0 hZ (hsep i j h)
    · subst j
      rw [ite_eq_left rfl, min_self]
      refine le_trans ?_ (le_add_of_nonneg_right hB)
      unfold A
      have hi := ht i
      field_simp
      exact le_rfl
    · rw [ite_eq_right h.ne, zero_add, min_comm, mul_comm (t i / Z)]
      exact cross_term (ht j) (ht i) h0 hZ (hsep j i h)
  calc
    _ ≤ ∑ _i : Fin d, 2 * A := by
      apply sum_le_sum
      intro i _
      refine le_trans (sum_le_sum (fun j _ => hterm i j)) ?_
      rw [sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith
    _ = _ := by simp [A]

/-- A quantitative obstruction on d levels, before choosing a query budget.
The observations may depend arbitrarily on the levels and their indices. -/
theorem separation_at {c : ℝ} (hc : 0 < c)
    (hk : 2 * ((k : ℝ) + 2) < c * (d : ℝ)) :
    ∃ (r : Fin d → ℝ) (w : Weights d),
      (∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
      ∀ q : Fin k → Fin d → ℝ, ∃ v : Weights d,
        (∀ j, (∑ i, v.val i * q j i) = ∑ i, w.val i * q j i) ∧
        cost r w < c * cost r v := by
  have hdp : 0 < d := by
    by_contra! h
    have hd := Nat.eq_zero_of_le_zero h
    rw [hd, Nat.cast_zero, mul_zero] at hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hd : 0 < (d : ℝ) := by exact_mod_cast hdp
  let a := (d : ℝ) + 2
  have ha : 1 ≤ a := by unfold a; linarith
  let t (i : Fin d) := a ^ (i.val + 1)
  have ht2 (i : Fin d) : 2 ≤ t i := by
    refine le_trans (show 2 ≤ a by unfold a; linarith) ?_
    simpa using (pow_le_pow_right₀ ha (show 1 ≤ i.val + 1 by omega))
  have ht (i : Fin d) : 0 < t i := by linarith [ht2 i]
  have hsep (i j : Fin d) (h : i < j) : t i * a ≤ t j := by
    unfold t
    rw [← pow_succ]
    exact pow_le_pow_right₀ ha (by omega)
  let Z := ∑ i, t i
  have hZ : 0 < Z := sum_pos (fun i _ => ht i) ⟨⟨0, hdp⟩, mem_univ _⟩
  let w : Weights d :=
    ⟨fun i => t i / Z, fun i => (div_pos (ht i) hZ).le,
      by rw [← sum_div, div_self hZ.ne']⟩
  let z (i : Fin d) := (t i)⁻¹
  let r (i : Fin d) := z i ^ 2
  have hr (i : Fin d) : r i ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    have hz : z i ≤ 1 / 2 := by
      unfold z
      rw [← one_div (t i)]
      exact one_div_le_one_div_of_le (by norm_num) (ht2 i)
    have hz' : 0 < z i := inv_pos.mpr (ht i)
    exact ⟨sq_nonneg _, by unfold r; nlinarith⟩
  have hw : cost r w ≤ (d : ℝ) * (2 * (1 / Z)^2) :=
    dense_upper t ht hsep w hZ (fun i => rfl)
  have hH : (∑ i, w.val i * z i) = (d : ℝ) * (1 / Z) := by
    calc
      _ = ∑ _i : Fin d, 1 / Z := by
        apply sum_congr rfl
        intro i _
        change t i / Z * (t i)⁻¹ = 1 / Z
        have hi := ht i
        field_simp
      _ = _ := by simp
  refine ⟨r, w, hr, fun q => ?_⟩
  let q' : Fin (k+1) → Fin d → ℝ := Fin.cons z q
  obtain ⟨v, s, hs, hv, hq⟩ := sparse w q'
  have hscale : (∑ i, v.val i * z i) = (d : ℝ) * (1 / Z) := by
    refine Eq.trans ?_ hH
    simpa [q'] using hq 0
  have hl : ((d : ℝ) * (1 / Z))^2 ≤ ((k : ℝ) + 2) * cost r v := by
    have h := sparse_lower z v s hs hv
    rw [hscale] at h
    simpa [r, show (1:ℝ) + 1 = 2 by norm_num, add_assoc] using h
  refine ⟨v, (fun j => by simpa [q'] using hq j.succ), ?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k : ℝ) + 2 by positivity)
  calc
    ((k : ℝ) + 2) * cost r w ≤ ((k : ℝ) + 2) * (d * (2 * (1 / Z)^2)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 2 * ((k : ℝ) + 2) * (d * (1 / Z)^2) := by ring
    _ < c * d * (d * (1 / Z)^2) := mul_lt_mul_of_pos_right hk (by positivity)
    _ = c * ((d : ℝ) * (1 / Z))^2 := by ring
    _ ≤ c * (((k : ℝ) + 2) * cost r v) := mul_le_mul_of_nonneg_left hl hc.le
    _ = _ := by ring

/-- Any fixed number of exact scalar linear queries admits indistinguishable
weights with an arbitrarily large cost ratio. -/
theorem separation (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (d : ℕ) (r : Fin d → ℝ) (w : Weights d),
      (∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
      ∀ q : Fin k → Fin d → ℝ, ∃ v : Weights d,
        (∀ j, (∑ i, v.val i * q j i) = ∑ i, w.val i * q j i) ∧
        cost r w < c * cost r v := by
  obtain ⟨d, hd⟩ := exists_nat_gt (2 * ((k : ℝ) + 2) / c)
  refine ⟨d, separation_at hc ?_⟩
  rw [mul_comm c]
  exact (div_lt_iff₀ hc).mp hd

end
end MinimaxTesting.Reliability
