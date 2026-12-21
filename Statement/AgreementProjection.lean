import Statement
import Statement.AgreementWords
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Products of centered equality kernels on uniform words. -/

set_option autoImplicit false
open Finset
open scoped BigOperators Classical

namespace MinimaxTesting.Agreement
noncomputable section

variable {F A : Type*} [Fintype F] [Fintype A]

theorem expect_prod_coord (s : Finset F) (f : F → A → ℝ) [Nonempty A] :
    (𝔼 x : F → A, ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, 𝔼 a, f i a := by
  let g (i : F) (a : A) := if i ∈ s then f i a else 1
  have hh : (𝔼 x : F → A, ∏ i, g i (x i)) = ∏ i, 𝔼 a, g i a := by
    simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum,
      prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  have h i : (𝔼 a, g i a) = if i ∈ s then 𝔼 a, f i a else 1 := by
    by_cases hi : i ∈ s <;> simp [g, hi]
  simp only [h, prod_ite_mem_eq] at hh
  simpa only [g, prod_ite_mem_eq] using hh

/-- The centered equality kernel on a single symbol. -/
def centered (x y : F) : ℝ := (if x = y then (Fintype.card F : ℝ) else 0) - 1

/-- Product of the centered equality kernels on a subset of positions. -/
def kernel (s : Finset F) (x y : F → F) : ℝ := ∏ i ∈ s, centered (x i) (y i)

theorem centered_mean [Nonempty F] (y : F) : (𝔼 x, centered x y) = 0 := by
  have h := expect_boole_mul' (fun _ : F => (1 : ℝ)) y
  simpa only [centered, expect_sub_distrib, Fintype.expect_const, sub_eq_zero, mul_one] using h

theorem centered_reproduce [Nonempty F] (u v : F) :
    (𝔼 x, centered x u * centered x v) = centered u v := by
  have h x : centered x u * centered x v =
      (if x = u then (Fintype.card F : ℝ) else 0) * centered x v - centered x v := by
    rw [centered, sub_mul, one_mul]
  simp_rw [h]
  rw [expect_sub_distrib, expect_boole_mul' (fun x => centered x v), centered_mean, sub_zero]

theorem kernel_reproduce [Nonempty F] (s : Finset F) (u v : F → F) :
    (𝔼 x, kernel s x u * kernel s x v) = kernel s u v := by
  simp only [kernel, ← prod_mul_distrib]
  rw [expect_prod_coord s (fun i x => centered x (u i) * centered x (v i))]
  simp_rw [centered_reproduce]

theorem sum_kernel (s : Finset F) (x y : F → F) :
    (∑ b ∈ s.powerset, kernel b x y) =
      if s ⊆ equalSet x y then (Fintype.card F : ℝ) ^ s.card else 0 := by
  unfold kernel
  rw [← prod_one_add]
  simp only [centered, add_sub_cancel, prod_ite_zero, prod_const, subset_iff, mem_equalSet]

theorem kernel_complete (x y : F → F) :
    (∑ b : Finset F, kernel b x y) =
      if x = y then (Fintype.card (F → F) : ℝ) else 0 := by
  have h : univ ⊆ equalSet x y ↔ x = y := by simp [subset_iff, funext_iff]
  simpa only [h, powerset_univ, card_univ, Fintype.card_fun, Nat.cast_pow]
    using sum_kernel univ x y

/-- The quadratic form of one subset kernel, on any finite collection of words. -/
def form (W : A → F → F) (f : A → ℝ) (s : Finset F) : ℝ :=
  𝔼 a, 𝔼 b, kernel s (W a) (W b) * (f a * f b)

theorem form_nonneg [Nonempty F] (W : A → F → F) (f : A → ℝ) (s : Finset F) :
    0 ≤ form W f s := by
  have he : form W f s =
      𝔼 x, (𝔼 a, kernel s x (W a) * f a) ^ 2 := by
    simp only [pow_two, expect_mul_expect]
    rw [expect_comm]
    refine expect_congr rfl fun a _ => ?_
    rw [expect_comm]
    refine expect_congr rfl fun b _ => ?_
    simp only [mul_mul_mul_comm (kernel s _ (W a)) (f a), ← expect_mul, kernel_reproduce]
  rw [he]
  exact expect_nonneg fun _ _ => sq_nonneg _

theorem sum_form [Nonempty F] (f : (F → F) → ℝ) :
    (∑ s, form id f s) = 𝔼 x, f x ^ 2 := by
  simp only [form, ← expect_sum_comm, ← sum_mul, kernel_complete, id_eq]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_boole_mul (fun y => f x * f y), pow_two]

variable [Nonempty A] [Nontrivial F]

private theorem full_block {W : A → F → F} {t : ℕ} (hW : UniformThrough W t)
    {b : Finset F} (hb : b.card ≤ t) :
    (𝔼 a, 𝔼 c, ∑ j ∈ b.powerset, kernel j (W a) (W c)) = 1 := by
  rw [expect_comm]
  have he (c : A) : (𝔼 a, ∑ j ∈ b.powerset, kernel j (W a) (W c)) = 1 := by
    have hp : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
    have h : (𝔼 a, if b ⊆ equalSet (W a) (W c) then (1 : ℝ) else 0) =
        1 / (Fintype.card F : ℝ)^b.card := by
      rw [Fintype.expect_eq_sum_div_card, sum_div]
      simpa only [ite_div, zero_div, uniform] using hW b hb (W c)
    simp_rw [sum_kernel]
    have he := congrArg (fun x => x * (Fintype.card F : ℝ)^b.card) h
    simpa only [expect_mul, ite_mul, one_mul, zero_mul, div_mul_cancel₀ _
      (pow_ne_zero _ hp.ne')] using he
  simp_rw [he]
  exact Fintype.expect_const _

private theorem kernel_le (s : Finset F) (x y : F → F) :
    kernel s x y ≤ (Fintype.card F - 1 : ℝ)^s.card := by
  have hq : (2 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  apply le_trans (le_abs_self _)
  rw [kernel, ← prod_const, abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [centered, abs_le]
  split <;> constructor <;> linarith

/-- Each subset of size at most t has a single nonzero summand in its kernel
expansion, coming from the empty subset. -/
theorem form_vanish {W : A → F → F} {t : ℕ} (hW : UniformThrough W t)
    {s : Finset F} (hs : s.card ≤ t) (hne : s.Nonempty) : form W 1 s = 0 := by
  have ha : ∑ b ∈ s.powerset, form W 1 b = 1 := by
    simpa only [form, Pi.one_apply, mul_one, expect_sum_comm] using full_block hW hs
  have he : form W 1 ∅ = 1 := by simp [form, kernel]
  have hem : ∅ ∈ s.powerset := by simp
  rw [← add_sum_erase _ _ hem, he] at ha
  have hmem : s ∈ s.powerset.erase ∅ :=
    mem_erase.mpr ⟨hne.ne_empty, mem_powerset.mpr (Subset.refl _)⟩
  have hh := single_le_sum (f := form W 1) (fun _ _ => form_nonneg W 1 _) hmem
  exact le_antisymm (by linarith) (form_nonneg _ _ _)

/-- Retain t coordinates of a larger set. Sum all nonnegative quadratic forms on
the retained coordinates while keeping the other factors fixed. -/
theorem form_bound {W : A → F → F} {t : ℕ} (hW : UniformThrough W t)
    {s : Finset F} (hs : t ≤ s.card) :
    form W 1 s ≤ (Fintype.card F - 1 : ℝ) ^ (s.card - t) := by
  obtain ⟨b, hb, hk⟩ := exists_subset_card_eq hs
  let d := s \ b
  have hd : d.card = s.card - t := by rw [show d = s \ b by rfl, card_sdiff_of_subset hb, hk]
  have he (a c : A) (j : Finset F) (hj : j ∈ b.powerset) :
      kernel (j ∪ d) (W a) (W c) = kernel j (W a) (W c) * kernel d (W a) (W c) := by
    apply prod_union
    exact Disjoint.mono_left (mem_powerset.mp hj) disjoint_sdiff_self_right
  calc
    form W 1 s = form W 1 (b ∪ d) := by rw [show b ∪ d = s from union_sdiff_of_subset hb]
    _ ≤ ∑ j ∈ b.powerset, form W 1 (j ∪ d) :=
      single_le_sum (f := fun j => form W 1 (j ∪ d)) (fun _ _ => form_nonneg _ _ _)
        (mem_powerset.mpr (Subset.refl _))
    _ ≤ (𝔼 a, 𝔼 c, ∑ j ∈ b.powerset, kernel j (W a) (W c)) *
        (Fintype.card F - 1 : ℝ)^d.card := by
      simp only [form, Pi.one_apply, mul_one, ← expect_sum_comm, expect_mul]
      refine expect_le_expect fun a _ => expect_le_expect fun c _ => ?_
      rw [sum_congr rfl (he a c), ← sum_mul]
      apply mul_le_mul_of_nonneg_left (kernel_le _ _ _)
      rw [sum_kernel]
      split <;> positivity
    _ = _ := by rw [full_block hW hk.le, one_mul, hd]

/-- Normalized coefficient for this subset in the joint distribution of two
coordinatewise permuted words. -/
def coefficient (W : A → F → F) (s : Finset F) : ℝ :=
  form W 1 s / (Fintype.card F - 1 : ℝ)^s.card

theorem coefficient_bound {W : A → F → F} {t : ℕ} (hW : UniformThrough W t)
    {s : Finset F} (hne : s.Nonempty) :
    coefficient W s ≤ 1 / (Fintype.card F - 1 : ℝ) ^ t := by
  have hp : (0 : ℝ) < Fintype.card F - 1 := sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card)
  rw [coefficient]
  rcases le_total s.card t with hs | hs
  · rw [form_vanish hW hs hne, zero_div]
    positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hh := mul_le_mul_of_nonneg_right (form_bound hW hs)
      (pow_nonneg hp.le t)
    rwa [← pow_add, Nat.sub_add_cancel hs] at hh

theorem coefficient_scale {q t : ℕ} (hq : 1 < q) (htq : 2*t ≤ q) :
    1 / (q - 1 : ℝ) ^ t ≤ 2 / (q : ℝ) ^ t := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have htq' : (2 : ℝ)*t ≤ q := by exact_mod_cast htq
  have hpos : (0 : ℝ) < q := by linarith
  have hl : (-2 : ℝ) ≤ -(1 / (q : ℝ)) := by
    linarith [div_le_one_of_le₀ hq'.le hpos.le]
  have he : (1 : ℝ) / 2 ≤ ((q : ℝ) - 1)^t / (q : ℝ)^t := by
    rw [← div_pow, sub_div, div_self hpos.ne', sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow hl t)
    field_simp
    linarith
  rw [le_div_iff₀ (by positivity)] at he
  rw [div_le_div_iff₀ (pow_pos (sub_pos.mpr hq') _) (by positivity)]
  linarith

end
end MinimaxTesting.Agreement
