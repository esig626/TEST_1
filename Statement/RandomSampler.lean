import Statement
import Statement.RandomLookup
import Statement.RandomBlocks

/-! Exact counts, conditional distribution and worst case comparison budgets for T18. -/
set_option autoImplicit false
namespace MinimaxTesting.Random
open Finset

variable {C b R : ℕ} {w : Fin C → ℕ} {p : ℕ → ℕ}

structure Result where
  value : Option ℕ
  blocks : ℕ
  probes : List ℕ

/-- Use the right endpoint as total, counting it separately from interior probes.
No prefix search is needed on failure. -/
def sample (C : ℕ) (p : ℕ → ℕ) (b R : ℕ) (x : Tape b R) : Result :=
  let s := draw (p C) b R x
  match s.1 with
  | none => ⟨none, s.2, []⟩
  | some t =>
    let ans := lookup p C t
    ⟨some ans.1, s.2, ans.2⟩

theorem sample_spec (h : IsPrefix w p) (b R : ℕ) (x : Tape b R) :
    let s := sample C p b R x
    s.blocks ≤ R ∧ s.blocks*b ≤ R*b ∧ s.probes.length ≤ Nat.clog 2 C ∧
    s.blocks + s.probes.length ≤ R + Nat.clog 2 C ∧
    (∀ j ∈ s.probes, 0 < j ∧ j < C) ∧
    ((s.value = none ∧ s.blocks = R ∧ s.probes = []) ∨
      ∃ i : Fin C, s.value = some i.val ∧ 0 < w i) := by
  obtain ⟨hb, hb', hf, ht⟩ := draw_spec (p C) b R x
  cases he : (draw (p C) b R x).1 with
  | none =>
    simp only [sample, he, List.length_nil, add_zero]
    exact ⟨hb, hb', Nat.zero_le _, hb.trans (Nat.le_add_right _ _),
      by simp, .inl ⟨trivial, hf he, trivial⟩⟩
  | some t =>
    obtain ⟨hp, hj, i, hi, hw, _⟩ := lookup_spec h (ht t he)
    simp only [sample, he]
    exact ⟨hb, hb', hp, Nat.add_le_add hb hp, hj, .inr ⟨i, congrArg some hi, hw⟩⟩

theorem sample_sum (h : IsPrefix w p) (hb : p C ≤ 2^b) (R : ℕ) (f : Option ℕ → ℕ) :
    (∑ x : Tape b R, f (sample C p b R x).value) =
      (2^b-p C)^R * f none + copies (p C) b R * ∑ i, w i * f (some i.val) := by
  let g := fun t => f (Option.map (fun j => (lookup p C j).1) t)
  calc
    _ = ∑ x : Tape b R, g (draw (p C) b R x).1 := by
      refine sum_congr rfl fun x _ => ?_
      cases he : (draw (p C) b R x).1 <;> simp [sample, he, g]
    _ = _ := by
      rw [draw_sum hb, ← lookup_sum h (fun i => f (some i))]
      rfl

/-- Counts over equiprobable tapes. -/
def hits (C : ℕ) (p : ℕ → ℕ) (b R : ℕ) (y : Option ℕ) : ℕ :=
  ∑ x : Tape b R, if (sample C p b R x).value = y then 1 else 0

def accepted (C : ℕ) (p : ℕ → ℕ) (b R : ℕ) : ℕ :=
  ∑ x : Tape b R, if (sample C p b R x).value = none then 0 else 1

theorem hits_none (h : IsPrefix w p) (hb : p C ≤ 2^b) (R : ℕ) :
    hits C p b R none = (2^b-p C)^R := by
  unfold hits
  rw [sample_sum h hb R (fun y => if y = none then 1 else 0)]
  simp

theorem hits_some (h : IsPrefix w p) (hb : p C ≤ 2^b) (R : ℕ) (i : Fin C) :
    hits C p b R (some i.val) = copies (p C) b R * w i := by
  unfold hits
  rw [sample_sum h hb R (fun y => if y = some i.val then 1 else 0)]
  simp [← Fin.ext_iff]

theorem accepted_eq (h : IsPrefix w p) (hb : p C ≤ 2^b) (R : ℕ) :
    accepted C p b R = copies (p C) b R * p C := by
  unfold accepted
  rw [sample_sum h hb R (fun y => if y = none then 0 else 1)]
  simp [h.total]

/-- Exact conditional probability of each label for a single capped draw.
For successive adaptive draws the success probabilities can vary by branch. -/
theorem conditional (h : IsPrefix w p) (hT : 0 < p C) (hb : p C ≤ 2^b) (hR : 0 < R) :
    0 < accepted C p b R ∧ ∀ i : Fin C,
      (hits C p b R (some i.val) : ℝ) / accepted C p b R = (w i : ℝ) / p C := by
  have hp := copies_pos (p C) b hR
  rw [accepted_eq h hb]
  refine ⟨Nat.mul_pos hp hT, fun i => ?_⟩
  rw [hits_some h hb, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity)

/-- Worst case unconditional rejection probability. -/
theorem failure (h : IsPrefix w p) (hb : p C ≤ 2^b) (hb' : 2^b ≤ 2*p C) (R : ℕ) :
    (hits C p b R none : ℝ) / Fintype.card (Tape b R) ≤ 1 / 2^R := by
  rw [hits_none h hb, tape_size, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast rejection_bound hb' R

end MinimaxTesting.Random
