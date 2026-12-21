import Statement
import Statement.MaskExperiment

/-! The optimized deficit is a weighted count of surviving labels. -/

set_option autoImplicit false
open MeasureTheory Finset
open scoped Classical

namespace MinimaxTesting.Mask
noncomputable section

variable {M q n : ℕ} {p : ℝ}

/-- Contribution of k surviving labels, before scaling by their common mass. -/
def gap (p : ℝ) (k : ℕ) : ℝ :=
  k - if p = 0 then (if k = 0 then 0 else 1) else (k : ℝ) ^ p⁻¹

@[simp] theorem gap_zero (p : ℝ) : gap p 0 = 0 := by
  by_cases h : p = 0
  · simp [gap, h]
  · simp [gap, h, Real.zero_rpow (inv_ne_zero h)]

@[simp] theorem gap_one (p : ℝ) : gap p 1 = 0 := by simp [gap]

theorem gap_nonneg (hp : p = 0 ∨ 1 ≤ p) (k : ℕ) : 0 ≤ gap p k := by
  by_cases hk : k = 0
  · simp [hk]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  unfold gap
  apply sub_nonneg.mpr
  split
  · simpa only [ite_eq_right hk] using hk'
  · rename_i h
    exact (Real.rpow_le_rpow_of_exponent_le hk' (inv_le_one_of_one_le₀
      (hp.resolve_left h))).trans_eq (Real.rpow_one _)

variable {B : Type*}

/-- All labels in the initial set retained by all masks. -/
def survivors (A : B → Finset (Fin M)) (s : Finset (Fin M)) (x : Fin n → B) :=
  s.filter (fun i => ∀ j, i ∈ A (x j))

@[simp] theorem mem_survivors {A : B → Finset (Fin M)} {s : Finset (Fin M)}
    {x : Fin n → B} {i : Fin M} :
    i ∈ survivors A s x ↔ i ∈ s ∧ ∀ j, i ∈ A (x j) := mem_filter

def countSum [Fintype B] (p : ℝ) (f : B → ℝ) (A : B → Finset (Fin M))
    (s : Finset (Fin M)) (n : ℕ) : ℝ :=
  ∑ x : Fin n → B, (∏ j, f (x j)) * gap p (survivors A s x).card

theorem countSum_zero [Fintype B] (p : ℝ) (f : B → ℝ) (A : B → Finset (Fin M))
    (s : Finset (Fin M)) : countSum p f A s 0 = gap p s.card := by
  simp [countSum, survivors]

theorem countSum_succ [Fintype B] (p : ℝ) (f : B → ℝ) (A : B → Finset (Fin M))
    (s : Finset (Fin M)) (n : ℕ) :
    countSum p f A s (n+1) = ∑ b, f b * countSum p f A (s ∩ A b) n := by
  unfold countSum
  let e : B × (Fin n → B) ≃ (Fin (n+1) → B) := Fin.consEquiv (fun _ => B)
  rw [← e.sum_comp (fun x => (∏ j, f (x j)) * gap p (survivors A s x).card),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have he : survivors A s (e (b,x)) = survivors A (s ∩ A b) x := by
    ext i
    change i ∈ survivors A s (Fin.cons b x) ↔ _
    simp [Fin.forall_fin_succ, and_assoc]
  rw [he, Fin.prod_univ_succ]
  change (f (Fin.cons (α := fun _ : Fin (n+1) => B) b x 0) * ∏ j : Fin n, f (Fin.cons (α := fun _ : Fin (n+1) => B) b x j.succ)) * _ = _
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

variable [NeZero M]

private theorem size_indicator (p : ℝ) (s : Finset (Fin M)) :
    size p (fun i => if i ∈ s then 1 else 0) =
    if p = 0 then (if s.card = 0 then 0 else 1) else (s.card : ℝ) ^ p⁻¹ := by
  unfold size
  split
  · by_cases h : s.card = 0
    · simp [card_eq_zero.mp h]
    rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    refine le_antisymm (sup'_le _ _ fun j _ => by split <;> simp) ?_
    simpa only [ite_eq_left hi] using
      le_sup' (s := univ) (fun j => if j ∈ s then (1 : ℝ) else 0) (mem_univ i)
  · rename_i hp
    unfold Power.norm
    simp only [ite_pow, Real.one_rpow, Real.zero_rpow hp, ← sum_filter]
    have h : univ.filter (fun i => i ∈ s) = s := by ext; simp
    simp [h]

private theorem point_gap (p : ℝ) (s : Finset (Fin M)) (c : ℝ) (hc : 0 ≤ c) :
    let x := fun i => c * (if i ∈ s then 1 else 0)
    (∑ i, x i) - size p x = c * gap p s.card := by
  intro x
  unfold x
  rw [← Finset.mul_sum, size_scale c hc _ (fun i => by split <;> simp), size_indicator,
    ← sum_filter]
  have h : univ.filter (fun i => i ∈ s) = s := by ext; simp
  simp [h, gap, mul_sub]

variable {W : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
variable (D : Design W M q) (P : Law W) (hn : 0 < n)

private theorem weighted_mass (x : Sample (Obs W M) n) (i : Fin M) :
    (flat M).val i * mass (row D P hn) i x =
      ((M : ℝ)⁻¹ * ∏ j, factor D P (x j)) *
        (if i ∈ survivors (mask D) univ x then 1 else 0) := by
  simp only [mass, row_atom, flat, mem_survivors, mem_univ, true_and]
  by_cases h : ∀ j, i ∈ mask D (x j)
  · simp only [ite_eq_left h, mul_one]
    exact congrArg ((M : ℝ)⁻¹ * ·) (prod_congr rfl fun j _ => by simp [prob, h j])
  · rw [ite_eq_right h, mul_zero]
    obtain ⟨j,hj⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ j) (by simp [prob, hj]), mul_zero]

private theorem sum_mass (i : Fin M) : ∑ x, mass (row D P hn) i x = 1 := by
  simp [mass_eq]

/-- The unrestricted score in terms of the cardinality of the intersection. -/
theorem row_count (hp : p = 0 ∨ 1 ≤ p) :
    score (row D P hn) p =
    (M : ℝ)⁻¹ * countSum p (factor D P) (mask D) univ n := by
  have ht : (∑ x, ∑ i, (flat M).val i * mass (row D P hn) i x) = 1 := by
    rw [sum_comm]
    simp only [← Finset.mul_sum, sum_mass, mul_one, (flat M).sum_one]
  rw [row_score D P hn hp, ← ht, objective, ← sum_sub_distrib, countSum, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [weighted_mass]
  rw [← mul_assoc]
  exact point_gap p _ _ (mul_nonneg (by positivity)
    (prod_nonneg fun _ _ => factor_nonneg D P _))

/-- The event that all observations were blank supplies a common risk floor. -/
theorem risk_floor :
    (1 - D.rate)^n * (1 - (M : ℝ)⁻¹) ≤ (row D P hn).minimaxRisk := by
  have h := row_count D P hn (Or.inl rfl : (0 : ℝ) = 0 ∨ 1 ≤ (0 : ℝ))
  rw [score, ite_eq_left rfl] at h
  rw [h, countSum]
  let b : Fin n → Obs W M := fun _ => .inl ()
  have hb : survivors (mask D) univ b = univ := by ext; simp [b, mask]
  have hx : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun x : Fin n → Obs W M =>
      (∏ j, factor D P (x j)) * gap 0 (survivors (mask D) univ x).card)
      (fun x _ => mul_nonneg (prod_nonneg fun _ _ => factor_nonneg D P _)
        (gap_nonneg (.inl rfl) _)) (mem_univ b)) (inv_pos.mpr hx).le)
  rw [hb, gap, ite_eq_left rfl]
  simp only [b, factor, prod_const, card_univ, Fintype.card_fin,
    ite_eq_right (NeZero.ne M)]
  apply le_of_eq
  field_simp

end
end MinimaxTesting.Mask
