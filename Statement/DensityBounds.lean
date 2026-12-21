import Statement
import Statement.PowerSupport

/-! Pointwise propagation of a multiplicative and an additive error. -/
set_option autoImplicit false
namespace MinimaxTesting.Power
noncomputable section
variable {M : ℕ}

theorem deficit_comparison (hne : (Finset.univ : Finset (Fin M)).Nonempty)
    (w : Weights M) {x y : Fin M → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ) (h : ∀ i, c * x i ≤ y i + δ) :
    c * deficit w x ≤ deficit w y + δ := by
  let p := (M : ℝ) + 2
  have hp : 1 < p := by unfold p; linarith [Nat.cast_nonneg (α := ℝ) M]
  let a (i : Fin M) := w.val i * x i
  let b (i : Fin M) := w.val i * y i
  let r := normal p b
  obtain ⟨hu,he,hl⟩ := normal_bounds hne hp (fun i => show 0 ≤ b i from
    mul_nonneg (w.nonnegative i) (hy i))
  have ht : c * (∑ i, (a i - a i * r i)) ≤
      ∑ i, (b i - b i * r i + w.val i * δ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : r i ∈ Set.Icc (0 : ℝ) 1 := hu i
    have hh : c * a i ≤ b i + w.val i * δ := by
      unfold a b
      linarith [mul_le_mul_of_nonneg_left (h i) (w.nonnegative i)]
    linarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hi.2),
      mul_nonneg (mul_nonneg (w.nonnegative i) hd) hi.1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, w.sum_one, one_mul] at ht
  have he' : ∑ i, b i * r i = norm p b := he
  rw [he'] at ht
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (hl a (fun i => mul_nonneg (w.nonnegative i) (hx i))) (∑ i, a i)) hc).trans ht

theorem pair_comparison {x y : Fin M → ℝ} {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (h : ∀ i, c * x i ≤ y i + δ) :
    c * pairMass x ≤ pairMass y + (M : ℝ)^2 * δ := by
  have hh (i j : Fin M) : c * min (x i) (x j) ≤ min (y i) (y j) + δ := by
    rw [← min_add_add_right]
    exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hc).trans (h i))
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hc).trans (h j))
  let row (v : Fin M → ℝ) (i : Fin M) := ∑ j ∈ Finset.univ.erase i, min (v i) (v j)
  have hr (i : Fin M) : c * row x i ≤ row y i + (M:ℝ) * δ := by
    unfold row
    rw [Finset.mul_sum]
    have ht := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ => hh i j
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at ht
    refine ht.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ hd) _)
    exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin M)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hu
  change c * ((∑ i, row x i) / 2) ≤ ((∑ i, row y i) / 2) + (M:ℝ)^2 * δ
  linarith [mul_nonneg (sq_nonneg (M:ℝ)) hd]

end
end MinimaxTesting.Power
