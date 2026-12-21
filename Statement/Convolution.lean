import Statement
import Statement.PrefixLaw

/-! Two-coordinate convolution on exponent pairs. The forward tables use only
the marginal of each non-discarded pair. Zero entries have zero outgoing
backward probabilities and cannot be reached from a positive terminal mass. -/
set_option autoImplicit false
namespace MinimaxTesting.Convolution
noncomputable section

abbrev Bin (d : ℕ) := Fin (d+1) × Fin (d+1)
abbrev State := ℕ × ℕ

variable {C d : ℕ}

def box (d n : ℕ) : Finset State :=
  Finset.range (n*d+1) ×ˢ Finset.range (n*d+1)

theorem mem_box (n : ℕ) (s : State) :
    s ∈ box d n ↔ s.1 ≤ n*d ∧ s.2 ≤ n*d := by
  simp [box]

theorem sizes (d n : ℕ) :
    Fintype.card (Bin d) = (d+1)^2 ∧
    (box d n).card = (n*d+1)^2 ∧
    (Finset.range (n+1) ×ˢ box d n).card = (n+1)*(n*d+1)^2 := by
  simp [Bin, box, sq]

def shift (k : Bin d) (s : State) : State :=
  (k.1.val + s.1, k.2.val + s.2)

def prev (k : Bin d) (s : State) : State :=
  (s.1 - k.1.val, s.2 - k.2.val)

theorem prev_shift (k : Bin d) (s : State) : prev k (shift k s) = s := by
  simp [prev, shift]

theorem shift_mem (k : Bin d) {s : State} {n : ℕ} (h : s ∈ box d n) :
    shift k s ∈ box d (n+1) := by
  rw [mem_box] at h
  rw [mem_box, Nat.succ_mul, Nat.add_comm (n*d) d]
  exact ⟨Nat.add_le_add (Nat.le_of_lt_succ k.1.isLt) h.1,
    Nat.add_le_add (Nat.le_of_lt_succ k.2.isLt) h.2⟩

/-- Detect underflow before using truncated natural subtraction. -/
def source (P : State → ℝ) (k : Bin d) (s : State) : ℝ :=
  if shift k (prev k s) = s then P (prev k s) else 0

/-- A forward table on pairs of accumulated exponents, starting at the origin. -/
def table (p : Bin d → ℝ) : ℕ → State → ℝ
  | 0, s => if s = (0,0) then 1 else 0
  | n+1, s => ∑ k, p k * source (table p n) k s

theorem outside (p : Bin d → ℝ) (n : ℕ) (s : State) (hs : s ∉ box d n) :
    table p n s = 0 := by
  induction n generalizing s with
  | zero =>
    have hn : s ≠ (0,0) := by
      intro he
      subst s
      exact hs (by simp [box])
    simp [table, hn]
  | succ n ih =>
    rw [table]
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold source
    split
    · next he =>
        have hn : prev k s ∉ box d n := fun h => hs (he ▸ shift_mem k h)
        rw [ih _ hn, mul_zero]
    · exact mul_zero _

theorem source_nonneg {P : State → ℝ} (hP : ∀ s, 0 ≤ P s) (k : Bin d) (s : State) :
    0 ≤ source P k s := by
  unfold source
  split
  · exact hP _
  · exact le_rfl

theorem table_nonneg {p : Bin d → ℝ} (hp : ∀ k, 0 ≤ p k) (n : ℕ) (s : State) :
    0 ≤ table p n s := by
  induction n generalizing s with
  | zero => simp [table]; split <;> simp
  | succ n ih =>
    rw [table]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (source_nonneg ih k s)

private theorem cancel_part {α : Type} [Fintype α] (a : α → ℝ) (ha : ∀ i, 0 ≤ a i)
    (i : α) : (∑ j, a j) * (a i / ∑ j, a j) = a i := by
  by_cases h : ∑ j, a j = 0
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp h i (Finset.mem_univ _)
    rw [h, zero_mul, hi]
  · exact mul_div_cancel₀ _ h

/-- Choose an exponent pair with probability proportional to its marginal
times the preceding table entry. -/
def transition (p : Bin d → ℝ) (n : ℕ) (s : State) (k : Bin d) : ℝ :=
  (p k * source (table p n) k s) / table p (n+1) s

theorem transition_cancel {p : Bin d → ℝ} (hp : ∀ k, 0 ≤ p k)
    (n : ℕ) (s : State) (k : Bin d) :
    table p (n+1) s * transition p n s k = p k * source (table p n) k s := by
  rw [transition, table]
  exact cancel_part _ (fun j => mul_nonneg (hp j)
    (source_nonneg (table_nonneg hp n) j s)) k

theorem transition_law {p : Bin d → ℝ} (hp : ∀ k, 0 ≤ p k) (n : ℕ) (s : State) :
    (∀ k, 0 ≤ transition p n s k) ∧
    (0 < table p (n+1) s → ∑ k, transition p n s k = 1) ∧
    (∀ k, 0 < transition p n s k → 0 < p k ∧ 0 < table p n (prev k s) ∧
      shift k (prev k s) = s) := by
  have hq (k : Bin d) := source_nonneg (table_nonneg hp n) k s
  refine ⟨fun k => div_nonneg (mul_nonneg (hp k) (hq k)) (table_nonneg hp _ _), ?_, ?_⟩
  · intro hs
    unfold transition
    rw [← Finset.sum_div, ← table, div_self hs.ne']
  · intro k hk
    have hs : 0 < table p (n+1) s := by
      rcases (table_nonneg hp (n+1) s).eq_or_lt with hz | hpos
      · simp [transition, ← hz] at hk
      · exact hpos
    have h : 0 < p k * source (table p n) k s :=
      (div_pos_iff_of_pos_right hs).mp hk
    have h1 := pos_of_mul_pos_left h (hq k)
    have h2 := pos_of_mul_pos_right h (hp k)
    unfold source at h2
    split at h2
    · next he => exact ⟨h1,h2,he⟩
    · exact (lt_irrefl _ h2).elim

/-- A discarded letter has no bin. -/
def part (w : Weights C) (c : Fin C → Option (Bin d)) (k : Bin d) (i : Fin C) : ℝ :=
  if c i = some k then w.val i else 0

def grouped (w : Weights C) (c : Fin C → Option (Bin d)) (k : Bin d) : ℝ :=
  ∑ i, part w c k i

theorem part_nonneg (w : Weights C) (c : Fin C → Option (Bin d)) (k : Bin d) (i : Fin C) :
    0 ≤ part w c k i := by
  unfold part
  split
  · exact w.nonnegative i
  · exact le_rfl

theorem grouped_nonneg (w : Weights C) (c : Fin C → Option (Bin d)) (k : Bin d) :
    0 ≤ grouped w c k :=
  Finset.sum_nonneg fun i _ => part_nonneg w c k i

/-- The conditional law inside the selected exponent pair. -/
def within (w : Weights C) (c : Fin C → Option (Bin d)) (k : Bin d) (i : Fin C) : ℝ :=
  part w c k i / grouped w c k

theorem within_cancel (w : Weights C) (c : Fin C → Option (Bin d)) (k : Bin d) (i : Fin C) :
    grouped w c k * within w c k i = part w c k i :=
  cancel_part _ (part_nonneg w c k) i

theorem within_law (w : Weights C) (c : Fin C → Option (Bin d)) (k : Bin d) :
    (∀ i, 0 ≤ within w c k i) ∧
    (0 < grouped w c k → ∑ i, within w c k i = 1) ∧
    (∀ i, 0 < within w c k i → c i = some k) := by
  refine ⟨fun i => div_nonneg (part_nonneg w c k i) (grouped_nonneg w c k), ?_, ?_⟩
  · intro hk
    unfold within
    rw [← Finset.sum_div]
    exact div_self hk.ne'
  · intro i hi
    by_contra hn
    simp [within, part, hn] at hi

end
end MinimaxTesting.Convolution
