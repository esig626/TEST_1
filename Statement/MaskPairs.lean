import Statement
import Statement.MaskSeries
import Statement.AgreementMask
import Mathlib.Data.Nat.Choose.Cast

/-! Two-position marginals control intersections of arbitrarily many words. -/

set_option autoImplicit false
open Finset
open scoped Classical

namespace MinimaxTesting.Mask
open Agreement
noncomputable section

variable {p : ℝ}

theorem gap_le_zeroOrder (hp : p = 0 ∨ 1 ≤ p) (k : ℕ) : gap p k ≤ gap 0 k := by
  rcases hp with rfl|h
  · exact le_rfl
  by_cases hk : k = 0
  · simp [hk]
  have h' := zero_lt_one.trans_le h
  rw [gap, gap, ite_eq_right h'.ne', ite_eq_left rfl, ite_eq_right hk]
  exact sub_le_sub_left (Real.one_le_rpow
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk) (inv_pos.mpr h').le) _

theorem gap_le_pairs (hp : p = 0 ∨ 1 ≤ p) (k : ℕ) :
    gap p k ≤ (k.choose 2 : ℝ) := by
  refine (gap_le_zeroOrder hp k).trans ?_
  by_cases hk : 2 ≤ k
  · have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [gap, ite_eq_left rfl, ite_eq_right (by omega : k ≠ 0), Nat.cast_choose_two]
    nlinarith
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show k ≤ 1 by omega) with h|h <;> simp [h]

theorem gap_le_card (p : ℝ) (k : ℕ) : gap p k ≤ k := by
  unfold gap
  apply sub_le_self
  split
  · split <;> simp
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

variable {F : Type*} [Fintype F] [Nonempty F] {M : ℕ}
variable (hM : 4 * Fintype.card F ^ 6 ≤ M) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
variable (P : Law (F → F)) (hP : SamePairs P.val (uniform (F → F)))

private theorem symbol_mem (i : F) (x y : F → F) :
    symbol hM (i,x i) ∈ (words hM hρ).sets y ↔ y i = x i := by
  simp only [words, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j,hj⟩
    have h := symbol_injective hM hj
    obtain rfl : j = i := congrArg Prod.fst h
    exact congrArg Prod.snd h
  · intro h
    exact ⟨i, by rw [h]⟩

include hP in
private theorem pair_mass (x : F → F) {s : Finset (Fin M)}
    (hs : s ∈ powersetCard 2 ((words hM hρ).sets x)) :
    (∑ y, if s ⊆ (words hM hρ).sets y then P.val y else 0) =
      1 / (Fintype.card F : ℝ)^2 := by
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  have ha := hsub (mem_insert_self a {b})
  have hb := hsub (mem_insert_of_mem (mem_singleton_self b))
  simp only [words, mem_image, mem_univ, true_and] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have hij : i ≠ j := by rintro rfl; contradiction
  simp only [insert_subset_iff, singleton_subset_iff, symbol_mem]
  rw [hP]
  have hu := uniform_words F {i,j} (card_le_univ _) x
  simpa only [insert_subset_iff, singleton_subset_iff, mem_equalSet, id_eq,
    card_pair hij] using hu

include hP in
private theorem pair_all (x : F → F) {s : Finset (Fin M)}
    (hs : s ∈ powersetCard 2 ((words hM hρ).sets x)) (l : ℕ) :
    (∑ y : Fin l → F → F,
      if ∀ j, s ⊆ (words hM hρ).sets (y j) then ∏ j, P.val (y j) else 0) =
      (1 / (Fintype.card F : ℝ)^2)^l := by
  have ht := Fintype.prod_sum (fun (_ : Fin l) (z : F → F) =>
    if s ⊆ (words hM hρ).sets z then P.val z else 0)
  simp only [Fintype.prod_ite_zero, pair_mass hM hρ P hP x hs,
    prod_const, card_univ, Fintype.card_fin] at ht
  rw [ht]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : ∀ j, s ⊆ (words hM hρ).sets (y j) <;> simp [h]

omit [Fintype F] [Nonempty F] in
private theorem pairs_expand {A : (F → F) → Finset (Fin M)} (x : F → F)
    {l : ℕ} (y : Fin l → F → F) :
    (((survivors A (A x) y).card.choose 2 : ℕ) : ℝ) =
      ∑ s ∈ powersetCard 2 (A x), if ∀ j, s ⊆ A (y j) then 1 else 0 := by
  rw [← sum_filter]
  have he : (powersetCard 2 (A x)).filter (fun s => ∀ j, s ⊆ A (y j)) =
      powersetCard 2 (survivors A (A x) y) := by
    ext s
    simp only [mem_filter, mem_powersetCard, subset_iff, mem_survivors]
    exact ⟨fun ⟨⟨ha,hb⟩,hc⟩ => ⟨fun i hi => ⟨ha hi, fun j => hc j hi⟩,hb⟩,
      fun ⟨ha,hb⟩ => ⟨⟨fun i hi => (ha hi).1,hb⟩, fun j i hi => (ha hi).2 j⟩⟩
  simp [he, card_powersetCard]

include hP in
/-- Even with the first word fixed, the expected number of surviving unordered
pairs equals the number of initial pairs times the product of their marginal masses. -/
theorem surviving_pairs (x : F → F) (l : ℕ) :
    let A := (words hM hρ).sets
    (∑ y : Fin l → F → F, (∏ j, P.val (y j)) *
      (((survivors A (A x) y).card.choose 2 : ℕ) : ℝ)) =
      ((Fintype.card F).choose 2 : ℝ) * (1 / (Fintype.card F : ℝ)^2)^l := by
  intro A
  simp only [pairs_expand, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  unfold A
  rw [sum_congr rfl (fun s hs => pair_all hM hρ P hP x hs l), sum_const, card_powersetCard,
    (words hM hρ).card, nsmul_eq_mul]

include hP in
/-- Bound on the order-p deficit from l+1 independent words, valid for all rates. -/
theorem moment_bounds (hp : p = 0 ∨ 1 ≤ p) (l : ℕ) :
    moment (words hM hρ) P p (l+1) ∈ Set.Icc (0 : ℝ)
      (((Fintype.card F).choose 2 : ℝ) * (1 / (Fintype.card F : ℝ)^2)^l) := by
  constructor
  · exact sum_nonneg fun _ _ => mul_nonneg
      (prod_nonneg fun _ _ => P.nonneg _) (gap_nonneg hp _)
  rw [moment, countSum_succ]
  calc
    _ ≤ ∑ x, P.val x * (((Fintype.card F).choose 2 : ℝ) *
        (1 / (Fintype.card F : ℝ)^2)^l) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg _)
      rw [univ_inter, ← surviving_pairs hM hρ P hP x l]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (gap_le_pairs hp _)
        (prod_nonneg fun _ _ => P.nonneg _)
    _ = _ := by rw [← sum_mul, P.total, one_mul]

include hP in
theorem moment_geometric (hp : p = 0 ∨ 1 ≤ p) (k : ℕ) :
    moment (words hM hρ) P p (k+2) ≤
      (1 / 2) * (1 / (Fintype.card F : ℝ)^2)^k := by
  have hq : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  refine (moment_bounds hM hρ P hP hp (k+1)).2.trans ?_
  rw [pow_succ', ← mul_assoc, Nat.cast_choose_two]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  field_simp
  nlinarith

include hP in
theorem moment_half (hp : p = 0 ∨ 1 ≤ p) (k : ℕ) :
    moment (words hM hρ) P p (k+2) ≤ 1 / 2 := by
  have hq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
  refine (moment_geometric hM hρ P hP hp k).trans (mul_le_of_le_one_right
    (by norm_num) (pow_le_one₀ (by positivity) ?_))
  rw [one_div]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hq)

end
end MinimaxTesting.Mask
