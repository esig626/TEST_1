import Statement
import Statement.AgreementProjection
import Statement.Imports.Permutations

/-! Permuting the alphabet independently at each word position. -/

set_option autoImplicit false
open Finset Equiv
open scoped BigOperators Classical

namespace MinimaxTesting.Agreement
noncomputable section

variable {F A : Type*} [Fintype F] [Fintype A] [Nontrivial F]

private theorem mean_perm (x : F) (f : F → ℝ) :
    (𝔼 σ : Perm F, f (σ x)) = 𝔼 a, f a := by
  have he (y : F) : (𝔼 σ : Perm F, f (σ x)) = 𝔼 σ : Perm F, f (σ y) := by
    apply Fintype.expect_equiv (Equiv.mulRight (swap x y))
    intro σ
    simp [Perm.mul_apply]
  calc
    _ = 𝔼 y, 𝔼 σ : Perm F, f (σ y) := by simp_rw [← he]; exact (Fintype.expect_const _).symm
    _ = _ := by
      rw [expect_comm]
      have h (σ : Perm F) : (𝔼 y, f (σ y)) = 𝔼 y, f y :=
        Fintype.expect_equiv σ _ _ (fun _ => rfl)
      simp_rw [h]
      exact Fintype.expect_const _

private theorem centered_perm (x y u v : F) :
    (𝔼 σ : Perm F, centered (σ x) u * centered (σ y) v) =
      centered x y / (Fintype.card F - 1 : ℝ) * centered u v := by
  let g (z : F) := 𝔼 σ : Perm F, centered (σ x) u * centered (σ z) v
  have hq : (0 : ℝ) < Fintype.card F - 1 :=
    sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card)
  have hx : g x = centered u v := by
    unfold g
    rw [mean_perm x (fun a => centered a u * centered a v), centered_reproduce]
  change g y = _
  by_cases hxy : x = y
  · subst y
    rw [hx, show centered x x = Fintype.card F - (1 : ℝ) by simp [centered], div_self hq.ne', one_mul]
  have hz (z : F) (hz : z ≠ x) : g z = g y := by
    apply Fintype.expect_equiv (Equiv.mulRight (swap z y))
    intro σ
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne hz.symm hxy]
  have he : ∑ z, g z = 0 := by
    rw [← Fintype.card_mul_expect]
    unfold g
    rw [expect_comm]
    have h (σ : Perm F) : (𝔼 z, centered (σ z) v) = 0 :=
      (Fintype.expect_equiv σ _ (fun z => centered z v) (fun _ => rfl)).trans (centered_mean v)
    simp only [← mul_expect, h, mul_zero, expect_const_zero]
  rw [← add_sum_erase _ _ (mem_univ x), hx,
    sum_congr rfl (fun z hm => hz z (mem_erase.mp hm).1), sum_const,
    nsmul_eq_mul, card_erase_of_mem (mem_univ x), card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one] at he
  rw [show centered x y = -1 by simp [centered, hxy]]
  field_simp
  linarith

/-- Joint density relative to independent uniform symbols. -/
theorem point_perm (x y u v : F) :
    (𝔼 σ : Perm F, (1 + centered (σ x) u) * (1 + centered (σ y) v)) =
      1 + centered x y / (Fintype.card F - 1 : ℝ) * centered u v := by
  simp only [add_mul, mul_add, one_mul, mul_one, expect_add_distrib]
  rw [mean_perm x (fun a => centered a u), mean_perm y (fun a => centered a v),
    centered_mean, centered_mean, centered_perm]
  simp

/-- Apply the same coordinate permutations to each draw from a law. -/
def scramble (θ : F → Perm F) (x : F → F) : F → F := fun i => θ i (x i)

private def point (x u : F → F) : ℝ := ∏ i, (1 + centered (x i) (u i))

private theorem point_eval (x : F → F) (f : (F → F) → ℝ) :
    (𝔼 u, point x u * f u) = f x := by
  have he (u : F → F) : point x u =
      if x = u then (Fintype.card (F → F) : ℝ) else 0 := by
    rw [point, prod_one_add]
    exact kernel_complete x u
  simp_rw [he]
  exact expect_boole_mul _ _

private theorem joint_density (x y u v : F → F) :
    (𝔼 θ, point (scramble θ x) u * point (scramble θ y) v) =
      ∑ s : Finset F, kernel s x y / (Fintype.card F - 1 : ℝ)^s.card * kernel s u v := by
  unfold point scramble
  simp only [← prod_mul_distrib]
  rw [expect_prod_coord univ (fun i (σ : Perm F) =>
    (1 + centered (σ (x i)) (u i)) * (1 + centered (σ (y i)) (v i)))]
  simp_rw [point_perm, prod_one_add, powerset_univ, prod_mul_distrib,
    prod_div_distrib, prod_const, kernel]

theorem mean_product (x y : F → F) (f : (F → F) → ℝ) :
    (𝔼 θ, f (scramble θ x) * f (scramble θ y)) =
      ∑ s : Finset F, kernel s x y / (Fintype.card F - 1 : ℝ)^s.card * form id f s := by
  have h θ : f (scramble θ x) * f (scramble θ y) =
      𝔼 u, 𝔼 v, (point (scramble θ x) u * point (scramble θ y) v) * (f u * f v) := by
    rw [← point_eval (scramble θ x) f, ← point_eval (scramble θ y) f, expect_mul_expect]
    simp only [mul_mul_mul_comm (point _ _) (f _)]
  simp_rw [h]
  rw [expect_comm]
  have hc (u : F → F) :
      (𝔼 θ, 𝔼 v, (point (scramble θ x) u * point (scramble θ y) v) * (f u * f v)) =
      𝔼 v, (∑ s : Finset F, kernel s x y / (Fintype.card F - 1 : ℝ)^s.card *
        kernel s u v) * (f u * f v) := by
    rw [expect_comm]
    simp only [← expect_mul, joint_density]
  simp_rw [hc]
  simp only [sum_mul, expect_sum_comm, form, id_eq, mul_assoc, mul_expect]

/-- Exact decomposition of the second moment over random coordinate permutations. -/
theorem permute_second (W : A → F → F) (f : (F → F) → ℝ) :
    (𝔼 θ, (𝔼 a, f (scramble θ (W a))) ^ 2) =
      ∑ s, coefficient W s * form id f s := by
  have he (a : A) :
      (𝔼 θ, 𝔼 b, f (scramble θ (W a)) * f (scramble θ (W b))) =
        𝔼 b, ∑ s : Finset F,
          kernel s (W a) (W b) / (Fintype.card F - 1 : ℝ)^s.card * form id f s := by
    rw [expect_comm]
    simp_rw [mean_product]
  simp only [pow_two, expect_mul_expect]
  rw [expect_comm]
  simp_rw [he]
  simp only [expect_sum_comm, coefficient, form, Pi.one_apply, mul_one,
    ← expect_mul, ← expect_div]

variable [Nonempty A]

private theorem permute_centered {W : A → F → F} {t : ℕ} (hW : UniformThrough W t)
    {f : (F → F) → ℝ} (hf : (𝔼 x, f x) = 0) :
    (𝔼 θ, (𝔼 a, f (scramble θ (W a))) ^ 2) ≤
      1 / (Fintype.card F - 1 : ℝ)^t * (𝔼 x, f x ^ 2) := by
  rw [permute_second, ← sum_form f, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rcases s.eq_empty_or_nonempty with he | hn
  · have hz : form id f ∅ = 0 := by
      simp only [form, kernel, prod_empty, one_mul, id_eq, ← mul_expect, hf,
        mul_zero, expect_const_zero]
    rw [he, hz, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (coefficient_bound hW hn) (form_nonneg _ _ _)

/-- Uniform projections through t imply a variance bound for every real test,
with one random permutation per position shared across the entire seed space. -/
theorem permute_variance {W : A → F → F} {t : ℕ} (hW : UniformThrough W t)
    (f : (F → F) → ℝ) :
    (𝔼 θ, ((𝔼 a, f (scramble θ (W a))) - 𝔼 x, f x) ^ 2) ≤
      1 / (Fintype.card F - 1 : ℝ)^t * (𝔼 x, f x ^ 2) := by
  let μ := 𝔼 x, f x
  let g x := f x - μ
  have hg : (𝔼 x, g x) = 0 := by
    simp only [g, expect_sub_distrib, Fintype.expect_const, μ, sub_self]
  have hv : (𝔼 x, g x ^ 2) ≤ 𝔼 x, f x ^ 2 := by
    simp only [g, sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
      ← mul_expect, Fintype.expect_const, μ]
    nlinarith [sq_nonneg (𝔼 x, f x)]
  have hq : (0 : ℝ) < Fintype.card F - 1 :=
    sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card)
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity :
      0 ≤ 1 / (Fintype.card F - 1 : ℝ)^t))
  simpa only [g, expect_sub_distrib, Fintype.expect_const, μ] using permute_centered hW hg

end
end MinimaxTesting.Agreement
