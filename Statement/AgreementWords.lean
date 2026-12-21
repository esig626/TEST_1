import Statement
import Statement.Agreement
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic

/-! Uniform subsets of positions, binomial moments and polynomial words. -/

set_option autoImplicit false
open Finset
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

variable {F A : Type*} [Fintype F] [Fintype A]

/-- Uniform mass on a finite set. -/
def uniform (A : Type*) [Fintype A] (_ : A) : ℝ := 1 / (Fintype.card A : ℝ)

/-- All positions where the two words agree. -/
def equalSet (x y : F → F) : Finset F := univ.filter (fun i => x i = y i)

@[simp] theorem mem_equalSet {x y : F → F} {i : F} :
    i ∈ equalSet x y ↔ x i = y i := by simp [equalSet]

/-- Count agreements between two independent draws of the seed. -/
def count (W : A → F → F) (a : A × A) : ℕ := (equalSet (W a.1) (W a.2)).card

/-- The law on every set of at most t positions is uniform. -/
def UniformThrough (W : A → F → F) (t : ℕ) : Prop :=
  ∀ s : Finset F, s.card ≤ t → ∀ y : F → F,
    (∑ a, if s ⊆ equalSet (W a) y then uniform A a else 0) =
      1 / (Fintype.card F : ℝ) ^ s.card

/-- It suffices to check the full size t. Sum over the possible symbol at one
additional position to step down to smaller sets. -/
theorem uniformThrough_of_top [Nonempty F] {W : A → F → F} {t : ℕ}
    (ht : t ≤ Fintype.card F)
    (h : ∀ s : Finset F, s.card = t → ∀ y : F → F,
      (∑ a, if s ⊆ equalSet (W a) y then uniform A a else 0) =
        1 / (Fintype.card F : ℝ) ^ s.card) : UniformThrough W t := by
  intro s hs
  induction d : t - s.card using Nat.strong_induction_on generalizing s with
  | ind d ih =>
    by_cases he : s.card = t
    · exact h s he
    have hlt : s.card < (univ : Finset F).card := by rw [card_univ]; omega
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hc : (insert i s).card = s.card + 1 := card_insert_of_notMem hi
    intro y
    have step (a : A) (b : F) :
        (insert i s ⊆ equalSet (W a) (Function.update y i b)) ↔
          b = W a i ∧ s ⊆ equalSet (W a) y := by
      rw [insert_subset_iff, mem_equalSet, Function.update_self, eq_comm]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hsub j hj
        have hj' := mem_equalSet.mp (hsub hj)
        rwa [mem_equalSet, ← Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) b y]
      · intro hsub j hj
        rw [mem_equalSet, Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact mem_equalSet.mp (hsub hj)
    have hsuma (a : A) :
        (if s ⊆ equalSet (W a) y then uniform A a else 0) =
        ∑ b : F, if insert i s ⊆ equalSet (W a) (Function.update y i b)
          then uniform A a else 0 := by
      simp [step, ite_and]
    simp_rw [hsuma]
    rw [sum_comm]
    have ih' := ih (t - (insert i s).card) (by omega) (insert i s) (by omega) rfl
    simp_rw [ih']
    rw [sum_const, card_univ, nsmul_eq_mul, hc, pow_succ]
    have hp : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
    field_simp

private theorem pair_event [Nonempty A] {W : A → F → F} {t : ℕ}
    (h : UniformThrough W t) {s : Finset F} (hs : s.card ≤ t) :
    (∑ a : A × A, if s ⊆ equalSet (W a.1) (W a.2) then uniform (A × A) a else 0) =
      1 / (Fintype.card F : ℝ) ^ s.card := by
  have hu (a b : A) : uniform (A × A) (a, b) = uniform A b * uniform A a := by
    simp [uniform, Fintype.card_prod]
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [hu, ← mul_ite_zero, ← mul_sum, h s hs]
  have hnorm : ∑ b, uniform A b = 1 := by
    have hp : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    simp [uniform, hp.ne']
  rw [← sum_mul, hnorm, one_mul]

private theorem choose_as_sum (s : Finset F) (j : ℕ) :
    (s.card.choose j : ℝ) =
      ∑ u ∈ powersetCard j (univ : Finset F), if u ⊆ s then (1 : ℝ) else 0 := by
  rw [← sum_filter]
  have he : (powersetCard j univ).filter (fun u => u ⊆ s) = powersetCard j s := by
    ext u
    simp [mem_powersetCard, and_comm]
  simp [he, card_powersetCard]

/-- Uniform coordinate projections imply the binomial moments for two draws. -/
theorem pair_matches [Nonempty A] {W : A → F → F} {t : ℕ}
    (h : UniformThrough W t) :
    Matches (uniform (A × A)) (count W) (Fintype.card F) t := by
  intro j hj
  simp only [count, choose_as_sum, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  have hs : ∀ s ∈ powersetCard j (univ : Finset F),
      (∑ a : A × A, if s ⊆ equalSet (W a.1) (W a.2) then uniform (A × A) a else 0) =
        1 / (Fintype.card F : ℝ) ^ j := by
    intro s hs
    have he := (mem_powersetCard.mp hs).2
    exact (pair_event h (he.trans_le hj)).trans (by rw [he])
  rw [sum_congr rfl hs, sum_const, card_powersetCard, card_univ, nsmul_eq_mul, term]
  ring

/-- The uniform law on all words gives independent uniform symbols. -/
theorem uniform_words (F : Type*) [Fintype F] [Nonempty F] :
    UniformThrough (id : (F → F) → F → F) (Fintype.card F) := by
  apply uniformThrough_of_top le_rfl
  intro s hs y
  have hu : s = univ := eq_univ_of_card s hs
  subst s
  have he (a : F → F) : univ ⊆ equalSet (id a) y ↔ a = y := by
    rw [subset_iff]
    simp [funext_iff]
  simp only [he]
  simp [uniform]

open Polynomial

/-- Evaluation of the polynomial with the supplied t coefficients, with the given
permutation of the alphabet at each position. -/
def word [Field F] {t : ℕ} (θ : F → Equiv.Perm F) (a : Fin t → F) (i : F) : F :=
  θ i (((degreeLTEquiv F t).symm a).val.eval i)

omit [Fintype F] in
private theorem natDegree_bound [Field F] {t : ℕ} (ht : 0 < t) (a : Fin t → F) :
    ((degreeLTEquiv F t).symm a).val.natDegree < t := by
  let p := (degreeLTEquiv F t).symm a
  change p.val.natDegree < t
  by_cases hz : p.val = 0
  · simpa [hz] using ht
  exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp p.prop)

omit [Fintype F] in
private theorem word_ext [Field F] {t : ℕ} (ht : 0 < t) (θ : F → Equiv.Perm F)
    {a b : Fin t → F} (s : Finset F) (hs : t ≤ s.card)
    (he : ∀ i ∈ s, word θ a i = word θ b i) : a = b := by
  apply (degreeLTEquiv F t).symm.injective
  apply Subtype.ext
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ s
  · exact fun i hi => (θ i).injective (he i hi)
  · exact (max_lt (natDegree_bound ht a) (natDegree_bound ht b)).trans_le hs

/-- On t prescribed positions the seed-to-symbol map is bijective. Every smaller
projection is therefore uniform as well. -/
theorem word_uniform [Field F] {t : ℕ} (ht : 0 < t) (htq : t ≤ Fintype.card F)
    (θ : F → Equiv.Perm F) :
    UniformThrough (word θ : (Fin t → F) → F → F) t := by
  apply uniformThrough_of_top htq
  intro s hs y
  let g : (Fin t → F) → (s → F) := fun a i => word θ a i.val
  have hg : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    refine ⟨fun a b hab => word_ext ht θ s hs.ge ?_, ?_⟩
    · exact fun i hi => congrFun hab ⟨i, hi⟩
    · simp [hs]
  obtain ⟨b, hb⟩ := hg.surjective (fun i => y i.val)
  have he (a : Fin t → F) : s ⊆ equalSet (word θ a) y ↔ a = b := by
    constructor
    · intro hsub
      apply hg.injective
      rw [hb]
      exact funext fun i => mem_equalSet.mp (hsub i.property)
    · rintro rfl i hi
      exact mem_equalSet.mpr (congrFun hb ⟨i, hi⟩)
  simp [he, uniform, hs]

/-- Distinct seeds agree on strictly fewer than t positions. -/
theorem word_support [Field F] {t : ℕ} (ht : 0 < t) (θ : F → Equiv.Perm F)
    (a : (Fin t → F) × (Fin t → F)) :
    count (word θ) a < t ∨ count (word θ) a = Fintype.card F := by
  by_cases hlt : count (word θ) a < t
  · exact Or.inl hlt
  have he : a.1 = a.2 := word_ext ht θ (equalSet (word θ a.1) (word θ a.2))
    (le_of_not_gt hlt) (fun _ hi => mem_equalSet.mp hi)
  right
  simp [count, he, equalSet]

/-- Probability that the two independent uniform seeds encode words with no agreements. -/
def pairZero (W : A → F → F) : ℝ := zeroMass (uniform (A × A)) (count W)

theorem uniform_zero (F : Type*) [Fintype F] [Nonempty F] :
    pairZero (id : (F → F) → F → F) =
      (1 - 1 / (Fintype.card F : ℝ)) ^ Fintype.card F := by
  let q := Fintype.card F
  have hs (a : (F → F) × (F → F)) :
      count id a < q ∨ count id a = q := (card_le_univ (equalSet a.1 a.2)).lt_or_eq
  have hm := (mass_formula Fintype.card_pos le_rfl (pair_matches (uniform_words F))
    (fun a _ => hs a)).2
  have hz : pairZero (id : (F → F) → F → F) = partialMass q (q+1) := by
    unfold pairZero
    rw [hm, partialMass, partialMass, sum_range_succ]
    simp [q, term]
  rw [hz, partialMass, sub_eq_neg_add, ← neg_div, add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, div_pow, term]
  ring

/-- Exact collision probability and no-agreement formula for polynomial words,
plus the gap against two independent uniform words over the same field. -/
theorem polynomial_separation [Field F] {t q : ℕ} (hcard : Fintype.card F = q)
    (ht : 2 ≤ t) (hq : 4 * t ^ 2 ≤ q) (θ : F → Equiv.Perm F) :
    let W := word θ (t := t)
    let U := (id : (F → F) → F → F)
    UniformThrough W t ∧
    (∑ a, if count W a = q then uniform _ a else 0) = 1 / (q : ℝ) ^ t ∧
    pairZero W = partialMass q t +
      (-1 : ℝ) ^ t * (((q-1).choose (t-1) : ℝ) / (q : ℝ) ^ t) ∧
    pairZero U = (1 - 1 / (q : ℝ)) ^ q ∧
    1 / (4 * (t.factorial : ℝ)) ≤ |pairZero U - pairZero W| ∧
    |pairZero U - pairZero W| ≤ 1 / (t.factorial : ℝ) := by
  subst q
  have ht0 : 0 < t := by omega
  have htq : t + 1 ≤ Fintype.card F := by nlinarith
  have hw := word_uniform ht0 (Nat.le_of_succ_le htq) θ
  have hm := pair_matches hw
  have hs := word_support ht0 θ
  have hr := pair_matches (uniform_words F)
  obtain ⟨hfull, hzero⟩ := mass_formula ht0 (Nat.le_of_succ_le htq) hm (fun a _ => hs a)
  refine ⟨hw, hfull, hzero, uniform_zero F, ?_⟩
  exact count_separation ht hq hm (fun a _ => hs a)
    (fun _ => by unfold uniform; positivity) (fun j hj => hr j (hj.trans htq))

end
end MinimaxTesting.Agreement
