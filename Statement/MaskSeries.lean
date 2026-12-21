import Statement
import Statement.MaskExpansion
import Statement.Imports.Abel

/-! Word masks with distinct ordered nonzero differences. -/

set_option autoImplicit false
open Finset
open scoped Classical

namespace MinimaxTesting.Mask
noncomputable section

variable {d M : ℕ}

private def code (j : Fin d) := 2 * d^2 * j.val + j.val^2

private theorem square_lt (j : Fin d) : j.val ^ 2 < d ^ 2 :=
  Nat.pow_lt_pow_left j.isLt (by decide)

private theorem code_lt (j : Fin d) : code j < 2 * d^2 * d := by
  calc
    _ < 2 * d^2 * (j.val + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_lt_add_left (by have := square_lt j; omega) _
    _ ≤ _ := Nat.mul_le_mul_left _ j.isLt

private theorem decode_pair (j k : Fin d) :
    (code j + code k) / (2 * d^2) = j.val + k.val := by
  have h : j.val^2 + k.val^2 < 2 * d^2 := by
    have := square_lt j
    have := square_lt k
    omega
  have he : code j + code k = j.val^2 + k.val^2 + (2 * d^2) * (j.val + k.val) := by
    unfold code
    ring
  rw [he, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]

private theorem pair_roots {x y z w : ℕ} (hs : x + y = z + w)
    (hsq : x^2 + y^2 = z^2 + w^2) : x = z ∨ x = w := by
  have hs' : (x : ℤ) + y = z + w := by exact_mod_cast hs
  have hsq' : (x : ℤ)^2 + (y : ℤ)^2 = (z : ℤ)^2 + (w : ℤ)^2 := by exact_mod_cast hsq
  rw [show (y : ℤ) = z + (w : ℤ) - x by omega] at hsq'
  have hprod : ((x : ℤ) - z) * ((x : ℤ) - w) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h|h <;> omega

/-- Encode the index j by 2d²j + j². No pairwise sum wraps around. -/
def encode (hM : 4 * d^2 * d ≤ M) (j : Fin d) : Fin M :=
  ⟨code j, (code_lt j).trans_le ((Nat.mul_le_mul_right d
    (Nat.mul_le_mul_right (d^2) (show 2 ≤ 4 by decide))).trans hM)⟩

variable (hM : 4 * d^2 * d ≤ M)

private theorem encode_add (j k : Fin d) :
    (encode hM j + encode hM k).val = code j + code k := by
  apply Fin.val_add_eq_of_add_lt
  change code j + code k < M
  apply lt_of_lt_of_le _ hM
  have h := Nat.add_lt_add (code_lt j) (code_lt k)
  convert h using 1
  ring

theorem encode_sidon {j k u v : Fin d}
    (h : encode hM j + encode hM k = encode hM u + encode hM v) :
    j = u ∨ j = v := by
  have he := congrArg Fin.val h
  rw [encode_add, encode_add] at he
  have hs : j.val + k.val = u.val + v.val := by rw [← decode_pair, he, decode_pair]
  have hsq : j.val^2 + k.val^2 = u.val^2 + v.val^2 := by
    unfold code at he
    have hmul := congrArg ((2 * d^2) * ·) hs
    rw [Nat.mul_add, Nat.mul_add] at hmul
    omega
  exact (pair_roots hs hsq).imp Fin.ext Fin.ext

theorem encode_injective : Function.Injective (encode hM) := by
  intro j k he
  have h := encode_sidon hM (congrArg₂ (· + ·) he he)
  exact h.elim id id

end

noncomputable section
variable {F : Type*} [Fintype F] {M : ℕ}

private def indices (F : Type*) [Fintype F] : (F × F) ≃ Fin (Fintype.card F ^ 2) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, sq])

variable (hM : 4 * Fintype.card F ^ 6 ≤ M)

include hM in
private theorem room : 4 * (Fintype.card F ^ 2)^2 * Fintype.card F ^ 2 ≤ M := by
  convert hM using 1
  ring

def symbol (z : F × F) := encode (room hM) (indices F z)

theorem symbol_injective : Function.Injective (symbol hM) :=
  (encode_injective (room hM)).comp (indices F).injective

theorem symbol_sidon {x y z w : F × F}
    (he : symbol hM x + symbol hM y = symbol hM z + symbol hM w) :
    x = z ∨ x = w :=
  (encode_sidon (room hM) he).imp (fun h => (indices F).injective h)
    (fun h => (indices F).injective h)

variable [Nonempty F] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)

/-- Each word retains the encodings of its position-symbol pairs. -/
def words : Design (F → F) M (Fintype.card F) where
  labels := by
    have h : 0 < Fintype.card F := Fintype.card_pos
    have h' := pow_pos h 6
    omega
  pos := Fintype.card_pos
  sets x := univ.image fun i => symbol hM (i,x i)
  card x := by
    rw [card_image_of_injective, card_univ]
    exact fun i j he => congrArg Prod.fst (symbol_injective hM he)
  rate := ρ
  bounds := hρ

private theorem mem_words {x : F → F} {i : Fin M} :
    i ∈ (words hM hρ).sets x ↔ ∃ j, symbol hM (j,x j) = i := by
  simp [words]

theorem words_separated [NeZero M] : Separated (words hM hρ) := by
  intro x y u v huv
  apply card_le_one_iff.mpr
  intro i j hi hj
  simp only [mem_inter, observedMask, mask, mem_filter, mem_univ, true_and, mem_words] at hi hj
  obtain ⟨⟨a,ha⟩, ⟨b,hb⟩⟩ := hi
  obtain ⟨⟨c,hc⟩, ⟨d,hd⟩⟩ := hj
  have he : symbol hM (a,x a) + symbol hM (d,y d) =
      symbol hM (c,x c) + symbol hM (b,y b) := by rw [ha,hb,hc,hd]; abel
  rcases symbol_sidon hM he with h|h
  · have ht := congrArg (symbol hM) h
    rw [ha,hc] at ht
    exact (Equiv.subRight u).injective ht
  · have ht := congrArg (symbol hM) h
    rw [ha,hb] at ht
    exact (huv ((Equiv.subLeft i).injective ht)).elim

/-- The unshifted two-word intersection is exactly the number of agreement positions. -/
theorem words_pair (x y : F → F) :
    ((words hM hρ).sets x ∩ (words hM hρ).sets y).card =
      (univ.filter fun j => x j = y j).card := by
  symm
  refine card_bij (fun i _ => symbol hM (i,x i)) ?_ ?_ ?_
  · intro i hi
    exact mem_inter.mpr ⟨(mem_words hM hρ).mpr ⟨i,rfl⟩,
      (mem_words hM hρ).mpr ⟨i, by rw [(mem_filter.mp hi).2]⟩⟩
  · intro i _ j _ he
    exact congrArg Prod.fst (symbol_injective hM he)
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_inter.mp hk
    obtain ⟨i,hi⟩ := (mem_words hM hρ).mp h1
    obtain ⟨j,hj⟩ := (mem_words hM hρ).mp h2
    have he := symbol_injective hM (hi.trans hj.symm)
    obtain rfl : i = j := congrArg Prod.fst he
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd he⟩, hi⟩

theorem moment_pair (P : Law (F → F)) (p : ℝ) :
    moment (words hM hρ) P p 2 =
      ∑ x, ∑ y, P.val x * P.val y * gap p (univ.filter fun i => x i = y i).card := by
  rw [moment, countSum_succ]
  refine sum_congr rfl fun x _ => ?_
  rw [countSum_succ, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [countSum_zero, univ_inter, words_pair, mul_assoc]

end
end MinimaxTesting.Mask
