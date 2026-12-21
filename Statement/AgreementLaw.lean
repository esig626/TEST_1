import Statement
import Statement.AgreementPermutation

/-! Word probabilities and exact finite scalar sums. -/

set_option autoImplicit false
open Finset
open scoped BigOperators Classical

namespace MinimaxTesting.Agreement
noncomputable section

variable {F A : Type*} [Fintype F] [Fintype A]

theorem sum_uniform_mul (f : A → ℝ) :
    (∑ a, uniform A a * f a) = 𝔼 a, f a := by
  simp only [uniform, ← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_one]

theorem uniform_sum [Nonempty A] : ∑ a, uniform A a = 1 := by
  simpa using sum_uniform_mul (fun _ : A => 1)

theorem uniform_pos [Nonempty A] (a : A) : 0 < uniform A a := by
  have hp : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  exact div_pos one_pos hp

/-- Mass function on all words induced by a uniform random seed. -/
def law (W : A → F → F) (x : F → F) : ℝ := 𝔼 a, if W a = x then (1 : ℝ) else 0

theorem law_nonneg (W : A → F → F) (x : F → F) : 0 ≤ law W x := by
  exact expect_nonneg fun _ _ => by split <;> norm_num

theorem sum_law_mul (W : A → F → F) (f : (F → F) → ℝ) :
    (∑ x, law W x * f x) = 𝔼 a, f (W a) := by
  simp only [law, expect_mul, ← expect_sum_comm, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]

theorem law_sum [Nonempty A] (W : A → F → F) : ∑ x, law W x = 1 := by
  simpa using sum_law_mul W (fun _ => 1)

/-- Probability of no matching position on two separate draws from the given mass. -/
def noAgreement (p : (F → F) → ℝ) : ℝ :=
  ∑ x, p x * ∑ y, p y * (if (equalSet x y).card = 0 then 1 else 0)

theorem noAgreement_law (W : A → F → F) : noAgreement (law W) = pairZero W := by
  have he : pairZero W =
      𝔼 a : A × A, if (equalSet (W a.1) (W a.2)).card = 0 then (1 : ℝ) else 0 := by
    rw [← sum_uniform_mul]
    simp only [pairZero, zeroMass, count, mul_ite, mul_one, mul_zero]
    rfl
  rw [he, ← univ_product_univ, expect_product, noAgreement]
  simp_rw [sum_law_mul]

theorem noAgreement_uniform [Nonempty F] :
    noAgreement (uniform (F → F)) = pairZero (id : (F → F) → F → F) := by
  have he : law (id : (F → F) → F → F) = uniform (F → F) := by
    funext x
    simp [law, uniform]
  rw [← he, noAgreement_law]

/-- Mass of a permuted polynomial word. -/
def codeLaw [Field F] (t : ℕ) (θ : F → Equiv.Perm F) : (F → F) → ℝ :=
  law (word θ (t := t))

/-- Variance in the finite-sum form needed for exact positive correction. -/
theorem code_variance [Field F] {t q : ℕ} (hcard : Fintype.card F = q)
    (ht : 0 < t) (htq : 2 * t ≤ q) (f : (F → F) → ℝ) :
    (∑ θ, uniform (F → Equiv.Perm F) θ *
      (∑ x, (codeLaw t θ x - uniform (F → F) x) * f x) ^ 2) ≤
      (2 / (q : ℝ)^t) * ∑ x, uniform (F → F) x * (f x)^2 := by
  subst q
  let W := word (t := t) (fun _ : F => Equiv.refl F)
  have hw : UniformThrough W t := word_uniform ht (by omega) _
  have hg := permute_variance hw f
  have hh := coefficient_scale Fintype.one_lt_card htq
  have hn : 0 ≤ 𝔼 x, (f x)^2 := expect_nonneg (fun _ _ => sq_nonneg _)
  simp only [sub_mul, sum_sub_distrib, codeLaw, sum_law_mul, sum_uniform_mul]
  exact hg.trans (mul_le_mul_of_nonneg_right hh hn)

/-- The gap for the same laws, in terms of two draws directly from the mass. -/
theorem code_gap [Field F] {t q : ℕ} (hcard : Fintype.card F = q)
    (ht : 2 ≤ t) (hq : 4 * t ^ 2 ≤ q) (θ : F → Equiv.Perm F) :
    1 / (4 * (t.factorial : ℝ)) ≤
      |noAgreement (uniform (F → F)) - noAgreement (codeLaw t θ)| := by
  rw [noAgreement_uniform, codeLaw, noAgreement_law]
  exact (polynomial_separation hcard ht hq θ).2.2.2.2.1

end
end MinimaxTesting.Agreement
