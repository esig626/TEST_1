import Statement
import Statement.RandomTree

/-! A common fair-bit block for finite integer draws of different widths. -/
set_option autoImplicit false
namespace MinimaxTesting.Tapes
open Finset Random

variable {B C b R H : ℕ}

/-- A full uniform tape, including all unused bits, even at early leaves. -/
abbrev Bits (H B R : ℕ) := Fin H → Tape B R

theorem size (H B R : ℕ) : Fintype.card (Bits H B R) = 2^(H*B*R) := by
  rw [show H*B*R = R*B*H by ac_rfl, pow_mul, ← tape_size]
  simp [Bits]

noncomputable def mean {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

theorem mean_const {α : Type} [Fintype α] [Nonempty α] (z : ℝ) :
    mean (fun _ : α => z) = z := by
  have hp : 0 < Fintype.card α := Fintype.card_pos
  rw [mean, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

/-- Uniform averaging over disjoint blocks. -/
theorem split_mean {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (e : γ ≃ α × β) (f : γ → ℝ) :
    mean f = mean (fun a => mean (fun b => f (e.symm (a, b)))) := by
  unfold mean
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type, Fintype.card_congr e,
    Fintype.card_prod, Nat.cast_mul, ← sum_div, mul_comm, div_mul_eq_div_div]

/-- Retain the first b bits in each of the R trials. -/
def cut (h : b ≤ B) (x : Tape B R) : Tape b R :=
  fun r i => x r (i.castLE h)

theorem cut_mean (h : b ≤ B) (f : Tape b R → ℝ) :
    mean (fun x : Tape B R => f (cut h x)) = mean f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  let e : Tape (b+k) R ≃ Tape b R × Tape k R :=
    ((Equiv.refl (Fin R)).arrowCongr (Fin.appendEquiv b k).symm).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  have he (x : Tape b R) (y : Tape k R) : cut h (e.symm (x,y)) = x :=
    congrArg Prod.fst (e.apply_symm_apply (x,y))
  rw [split_mean e]
  simp_rw [he, mean_const]

/-- A node fixes its integer masses and cumulative table before reading the block. -/
structure Row (B C : ℕ) where
  w : Fin C → ℕ
  p : ℕ → ℕ
  b : ℕ
  hp : IsPrefix w p
  pos : 0 < p C
  le : b ≤ B

def Row.call (a : Row B C) (x : Tape B R) : Result :=
  sample C a.p a.b R (cut a.le x)

/-- Convert the lookup into a finite index, preserving rejection. The extra
out-of-range case cannot occur under the prefix specification. -/
def index (C : ℕ) : Option ℕ → Option (Fin C)
  | none => none
  | some i => if h : i < C then some ⟨i,h⟩ else none

theorem call_spec (a : Row B C) (x : Tape B R) :
    let s := a.call x
    s.blocks*a.b ≤ B*R ∧
      ((s.value = none ∧ index C s.value = none) ∨
        ∃ i : Fin C, s.value = some i.val ∧ index C s.value = some i ∧ 0 < a.w i) := by
  obtain ⟨_,hb,_,_,_,ho⟩ := sample_spec a.hp a.b R (cut a.le x)
  refine ⟨hb.trans ((Nat.mul_le_mul_left R a.le).trans_eq (Nat.mul_comm R B)), ?_⟩
  rcases ho with ⟨he,_⟩ | ⟨i,he,hi⟩
  · exact .inl ⟨he, by rw [Row.call, he]; rfl⟩
  · exact .inr ⟨i,he,by simp [Row.call, he, index],hi⟩

/-- Evaluate a test with zero payoff on failure. -/
def reward {α : Type} (f : α → ℝ) : Option α → ℝ
  | none => 0
  | some i => f i

theorem row_mean (a : Row B C) (R : ℕ) (f : Fin C → ℝ) :
    mean (fun x : Tape B R => reward f (index C (a.call x).value)) =
      ∑ i, subLaw C a.p a.b R i * f i := by
  let out := fun x : Tape a.b R => (sample C a.p a.b R x).value
  have decomp (x : Tape a.b R) :
      reward f (index C (out x)) =
        ∑ i : Fin C, (if out x = some i.val then (1:ℝ) else 0) * f i := by
    rcases (sample_spec a.hp a.b R x).2.2.2.2.2 with ⟨he,_⟩ | ⟨i,he,_⟩
    · simp [out, he, index, reward]
    · simp [out, he, index, reward, ← Fin.ext_iff]
  change mean (fun x : Tape B R => reward f (index C (out (cut a.le x)))) = _
  rw [cut_mean a.le (fun x => reward f (index C (out x)))]
  unfold mean
  simp_rw [decomp]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, subLaw, div_mul_eq_mul_div]
  simp [hits, out]

end MinimaxTesting.Tapes
