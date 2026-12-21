import Statement
import Statement.OverlapProposal
import Statement.Optimization

/-! Explicit supporting coefficients for the normalized power deficit. -/
set_option autoImplicit false
namespace MinimaxTesting.Power
noncomputable section
variable {M : ℕ}

/-- Lean's zero denominator convention selects a zero vector at the origin. -/
def normal (p : ℝ) (x : Fin M → ℝ) (i : Fin M) :=
  (x i / norm p x) ^ (p-1)

theorem normal_bounds (hne : (Finset.univ : Finset (Fin M)).Nonempty)
    {p : ℝ} (hp : 1 < p) {x : Fin M → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∀ i, normal p x i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∑ i, x i * normal p x i) = norm p x ∧
    ∀ y : Fin M → ℝ, (∀ i, 0 ≤ y i) → (∑ i, y i * normal p x i) ≤ norm p y := by
  have hle (i : Fin M) : x i ≤ norm p x :=
    (Finset.le_sup' x (Finset.mem_univ i)).trans (interpolation hne hp.le hx).1
  have hn : 0 ≤ norm p x := Real.rpow_nonneg (Finset.sum_nonneg
    fun i _ => Real.rpow_nonneg (hx i) _) _
  have hp' := sub_pos.mpr hp
  rcases hn.eq_or_lt with h0|hpos
  · have he (i : Fin M) : normal p x i = 0 := by
      simp [normal, ← h0, Real.zero_rpow hp'.ne']
    refine ⟨fun i => by simp [he], by simp [he,← h0], fun y hy => ?_⟩
    simp only [he, mul_zero, Finset.sum_const_zero]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hy i) _) _
  have hu (i : Fin M) : normal p x i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg (div_nonneg (hx i) hn) _,
      Real.rpow_le_one (div_nonneg (hx i) hn) ((div_le_one hpos).mpr (hle i)) hp'.le⟩
  have hpow : norm p x ^ p = ∑ i, x i ^ p :=
    Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hx i) p)
      (zero_lt_one.trans hp).ne'
  have hsum : ∑ i, (x i / norm p x) ^ p = 1 := by
    simp_rw [Real.div_rpow (hx _) hn, ← Finset.sum_div, ← hpow]
    exact div_self (Real.rpow_pos_of_pos hpos p).ne'
  refine ⟨hu, ?_, fun y hy => ?_⟩
  · calc
      _ = ∑ i, norm p x * (x i / norm p x) ^ p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have he : (x i / norm p x) ^ p =
            (x i / norm p x) * (x i / norm p x) ^ (p-1) := by
          have h := Real.rpow_add_of_nonneg (div_nonneg (hx i) hn) hp'.le zero_le_one
          rw [sub_add_cancel, Real.rpow_one, mul_comm] at h
          exact h
        rw [he, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
        rfl
      _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]
  · have hc := Real.HolderConjugate.conjExponent hp
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := y) (g := normal p x) hc
      (fun i _ => hy i) (fun i _ => (hu i).1)
    have he (i : Fin M) : normal p x i ^ Real.conjExponent p = (x i / norm p x) ^ p := by
      rw [normal, ← Real.rpow_mul (div_nonneg (hx i) hn), hc.sub_one_mul_conj]
    simp_rw [he,hsum, Real.one_rpow, mul_one, one_div] at h
    exact h

def gain (w : Weights M) (z : Fin M → ℝ) (i : Fin M) :=
  let p := (M : ℝ) + 2
  (z i - z i * normal p (fun j => w.val j * z j) i) / pairMass z

theorem gain_support (hne : (Finset.univ : Finset (Fin M)).Nonempty)
    (w : Weights M) {z : Fin M → ℝ} (hz : ∀ i, 0 ≤ z i) :
    (∀ i, 0 ≤ gain w z i) ∧ MW.avg w (gain w z) = normalized w z ∧
      ∀ v : Weights M, normalized v z ≤ MW.avg v (gain w z) := by
  let p := (M : ℝ) + 2
  let f (v : Weights M) (i : Fin M) := v.val i * z i
  have hf (v : Weights M) (i : Fin M) : 0 ≤ f v i := mul_nonneg (v.nonnegative _) (hz _)
  have hp : 1 < p := by unfold p; linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨hu,he,hl⟩ := normal_bounds hne hp (hf w)
  have h := deficit_bounds w hz hne
  have hd := h.1.trans h.2
  have hs (v : Weights M) : MW.avg v (gain w z) =
      ((∑ i, f v i) - ∑ i, f v i * normal p (f w) i) / pairMass z := by
    unfold MW.avg gain
    simp only [← mul_div_assoc, ← Finset.sum_div,mul_sub,← mul_assoc,Finset.sum_sub_distrib]
    rfl
  refine ⟨fun i => div_nonneg
    (sub_nonneg.mpr (mul_le_of_le_one_right (hz i) (hu i).2)) hd, ?_, fun v => ?_⟩
  · rw [hs, he]
    rfl
  · rw [hs]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hl _ (hf v)) _) hd

end
end MinimaxTesting.Power
