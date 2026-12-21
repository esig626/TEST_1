import Statement
import Statement.TapesRow

/-! Bounded adaptive computations on a common finite space of fair bits. -/
set_option autoImplicit false
namespace MinimaxTesting.Tapes
open Finset Random

variable {α : Type} {B C R H : ℕ}

/-- Data at each node are set by its history of successful indices. -/
inductive Tree (α : Type) (B : ℕ) : ℕ → Type
  | tip {H : ℕ} (y : α) : Tree α B H
  | node {H C : ℕ} (a : Row B C) (next : Fin C → Tree α B H) : Tree α B (H+1)

/-- Run one branch only. Return failure immediately on rejection. The second
component counts bits in the tested trials, excluding padding. -/
def Tree.run : {H : ℕ} → Tree α B H → Bits H B R → Option α × ℕ
  | _, .tip y, _ => (some y, 0)
  | _, .node a next, x =>
    let s := a.call (x 0)
    let used := s.blocks * a.b
    match index _ s.value with
    | none => (none, used)
    | some i =>
      let rest := (next i).run (fun j => x j.succ)
      (rest.1, used + rest.2)

theorem run_bits (t : Tree α B H) (x : Bits H B R) :
    (t.run x).2 ≤ H*B*R := by
  induction t with
  | tip => exact Nat.zero_le _
  | @node H C a next ih =>
    have hb := (call_spec a (x 0)).1
    rw [Tree.run, show (H+1)*B*R = B*R + H*B*R by ring]
    dsimp only
    split
    · exact hb.trans (Nat.le_add_right _ _)
    · rename_i i _
      exact Nat.add_le_add hb (ih i (fun j => x j.succ))

noncomputable section

/-- Subprobability recursion. Retain the full unconditional factor at each
node, even if different histories give different acceptance probabilities. -/
def Tree.capped (R : ℕ) (f : α → ℝ) : {H : ℕ} → Tree α B H → ℝ
  | _, .tip y => f y
  | _, .node a next => ∑ i, subLaw _ a.p a.b R i * (next i).capped R f

/-- Given the first block, average over the remaining independent blocks. -/
theorem suffix_mean (a : Row B C) (next : Fin C → Tree α B H)
    (x : Tape B R) (f : α → ℝ) :
    mean (fun y : Bits H B R => reward f ((Tree.node a next).run (Fin.cons x y)).1) =
    reward (fun i => mean (fun y : Bits H B R => reward f ((next i).run y).1))
      (index C (a.call x).value) := by
  cases he : index C (a.call x).value <;>
    simp [Tree.run, he, reward, mean_const]

theorem run_mean (t : Tree α B H) (R : ℕ) (f : α → ℝ) :
    mean (fun x : Bits H B R => reward f (t.run x).1) = t.capped R f := by
  induction t with
  | tip y => exact mean_const (f y)
  | @node H C a next ih =>
    let e : Tape B R × Bits H B R ≃ Bits (H+1) B R :=
      Fin.consEquiv (fun _ => Tape B R)
    rw [split_mean e.symm]
    change mean (fun x : Tape B R => mean (fun y : Bits H B R =>
      reward f ((Tree.node a next).run (Fin.cons x y)).1)) = _
    simp_rw [suffix_mean, ih]
    exact row_mean a R (fun i => (next i).capped R f)

/-- The ideal computation has no rejection and normalized integer weights. -/
def Tree.ideal (f : α → ℝ) : {H : ℕ} → Tree α B H → ℝ
  | _, .tip y => f y
  | _, .node a next => ∑ i, (idealLaw a.hp a.pos).val i * (next i).ideal f

/-- Sufficient width bounds for the optional comparison to the ideal computation. -/
def Tree.widths : {H : ℕ} → Tree α B H → Prop
  | _, .tip _ => True
  | _, @Tree.node _ _ _ C a next =>
      a.p C ≤ 2^a.b ∧ 2^a.b ≤ 2*a.p C ∧ ∀ i, (next i).widths

/-- Turn a real-valued test in the unit interval into T18's abstract tree. -/
theorem realizes (t : Tree α B H) (ht : t.widths) (R : ℕ)
    (f : α → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    ∃ u : Random.Tree (1 / 2^R) H, u.ideal = t.ideal f ∧ u.capped = t.capped R f := by
  induction t with
  | tip y => exact ⟨.tip (f y) (hf y).1 (hf y).2, rfl, rfl⟩
  | @node H C a next ih =>
    obtain ⟨hb,hb',hn⟩ := ht
    choose u hu hv using fun i => ih i (hn i)
    refine ⟨.node _ _ (subLaw_spec a.hp a.pos hb hb' R) u, ?_, ?_⟩
    · simp only [Random.Tree.ideal, Tree.ideal, hu]
    · simp only [Random.Tree.capped, Tree.capped, hv]

theorem run_bound (t : Tree α B H) (ht : t.widths) (R : ℕ)
    (f : α → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    let z := mean (fun x : Bits H B R => reward f (t.run x).1)
    0 ≤ z ∧ z ≤ t.ideal f ∧ t.ideal f ≤ 1 ∧ t.ideal f - z ≤ H * (1 / 2^R) := by
  obtain ⟨u,hu,hv⟩ := realizes t ht R f hf
  dsimp only
  rw [run_mean, ← hv, ← hu]
  exact tree_bound (by positivity) u

/-- Full terminal law, with any chosen payoff for failure. Subtracting its
value on successful paths permits a single use of the subprobability law. -/
theorem terminal_mean (t : Tree α B H) (R : ℕ) (g : Option α → ℝ) :
    mean (fun x : Bits H B R => g (t.run x).1) =
      g none + t.capped R (fun y => g (some y) - g none) := by
  let f := fun y => g (some y) - g none
  have e (v) : g v = g none + reward f v := by
    cases v <;> simp [f, reward]
  calc
    _ = mean (fun x : Bits H B R => g none + reward f (t.run x).1) :=
      congrArg mean (funext (fun x => e (t.run x).1))
    _ = mean (fun _ : Bits H B R => g none) +
          mean (fun x : Bits H B R => reward f (t.run x).1) := by
      rw [mean, sum_add_distrib, add_div]
      rfl
    _ = _ := by rw [mean_const, run_mean]

/-- Probability of any terminal event, including events counting rejection. -/
theorem terminal_count (t : Tree α B H) (R : ℕ) (P : Option α → Prop) [DecidablePred P] :
    let g := fun y => if P y then (1:ℝ) else 0
    ((univ.filter fun x : Bits H B R => P (t.run x).1).card : ℝ) / 2^(H*B*R) =
      g none + t.capped R (fun y => g (some y) - g none) := by
  intro g
  rw [← terminal_mean t R g, mean, size]
  simp [g, ← sum_filter]

/-- Joint replay target for padding, execution, terminal law and error. -/
def Guarantees : Prop :=
    (∀ H B R, Fintype.card (Bits H B R) = 2^(H*B*R)) ∧
    (∀ {b B R : ℕ} (h : b ≤ B) (f : Tape b R → ℝ),
      mean (fun x : Tape B R => f (cut h x)) = mean f) ∧
    (∀ {B C : ℕ} (a : Row B C) (R : ℕ),
      (∀ x : Tape B R, let s := a.call x
        s.blocks*a.b ≤ B*R ∧
          ((s.value = none ∧ index C s.value = none) ∨
            ∃ i : Fin C, s.value = some i.val ∧ index C s.value = some i ∧ 0 < a.w i)) ∧
      ∀ f : Fin C → ℝ, mean (fun x : Tape B R => reward f (index C (a.call x).value)) =
        ∑ i, subLaw C a.p a.b R i * f i) ∧
    (∀ {α : Type} {B H : ℕ} (t : Tree α B H) (R : ℕ),
      (∀ x : Bits H B R, (t.run x).2 ≤ H*B*R) ∧
      (∀ f : α → ℝ, mean (fun x : Bits H B R => reward f (t.run x).1) = t.capped R f) ∧
      (∀ g : Option α → ℝ, mean (fun x : Bits H B R => g (t.run x).1) =
        g none + t.capped R (fun y => g (some y) - g none)) ∧
      (∀ (P : Option α → Prop) [DecidablePred P],
        let g := fun y => if P y then (1:ℝ) else 0
        ((univ.filter fun x : Bits H B R => P (t.run x).1).card : ℝ) / 2^(H*B*R) =
          g none + t.capped R (fun y => g (some y) - g none)) ∧
      (t.widths → ∀ f : α → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
        let z := mean (fun x : Bits H B R => reward f (t.run x).1)
        0 ≤ z ∧ z ≤ t.ideal f ∧ t.ideal f ≤ 1 ∧ t.ideal f - z ≤ H * (1 / 2^R)))

theorem guarantees : Guarantees :=
  ⟨size, cut_mean, fun a R => ⟨call_spec a, row_mean a R⟩,
    fun t R => ⟨run_bits t, run_mean t R, terminal_mean t R, terminal_count t R,
      fun ht => run_bound t ht R⟩⟩

end
end MinimaxTesting.Tapes
