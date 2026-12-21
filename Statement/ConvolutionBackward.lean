import Statement
import Statement.Convolution
import Statement.PrefixProduct

/-! Backward decoding of a two-coordinate endpoint. The expectation is written
as finite sums for its semantics. Each draw follows only one branch. -/
set_option autoImplicit false
namespace MinimaxTesting.Convolution
noncomputable section

variable {C d : ℕ}

/-- The first letter is the last increment in the forward recurrence. -/
def finish (c : Fin C → Option (Bin d)) : (n : ℕ) → (Fin n → Fin C) → Option State
  | 0, _ => some (0,0)
  | n+1, x => (c (x 0)).bind fun k => (finish c n (Fin.tail x)).map (shift k)

theorem finish_mem (c : Fin C → Option (Bin d)) (n : ℕ) (x : Fin n → Fin C)
    (s : State) (hs : finish c n x = some s) : s ∈ box d n := by
  induction n generalizing s with
  | zero =>
    simp [finish] at hs
    subst s
    simp [box]
  | succ n ih =>
    rw [finish] at hs
    cases hi : c (x 0) with
    | none => simp [hi] at hs
    | some k =>
      cases hx : finish c n (Fin.tail x) with
      | none => simp [hi,hx] at hs
      | some t =>
        simp [hi,hx] at hs
        subst s
        exact shift_mem k (ih _ _ hx)

def backward (w : Weights C) (c : Fin C → Option (Bin d)) :
    (n : ℕ) → State → ((Fin n → Fin C) → ℝ) → ℝ
  | 0, _, f => f default
  | n+1, s, f => ∑ k, transition (grouped w c) n s k *
      ∑ i, within w c k i * backward w c n (prev k s) (fun x => f (Fin.cons i x))

theorem backward_one (w : Weights C) (c : Fin C → Option (Bin d))
    (n : ℕ) (s : State) (hs : 0 < table (grouped w c) n s) :
    backward w c n s (fun _ => 1) = 1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h0,hsum,hpos⟩ := transition_law (grouped_nonneg w c) n s
    rw [backward]
    refine Eq.trans ?_ (hsum hs)
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases (h0 k).eq_or_lt with he | he
    · rw [← he, zero_mul]
    · obtain ⟨hk,ht,_⟩ := hpos k he
      simp_rw [ih _ ht, mul_one, (within_law w c k).2.1 hk, mul_one]

private theorem step_cancel (w : Weights C) (c : Fin C → Option (Bin d))
    (n : ℕ) (s : State) (A : Bin d → Fin C → ℝ) :
    table (grouped w c) (n+1) s *
      (∑ k, transition (grouped w c) n s k * ∑ i, within w c k i * A k i) =
      MW.avg w (fun i => (c i).elim 0 (fun k => source (table (grouped w c) n) k s * A k i)) := by
  have he (k : Bin d) (i : Fin C) :
      table (grouped w c) (n+1) s *
        (transition (grouped w c) n s k * (within w c k i * A k i)) =
        part w c k i * (source (table (grouped w c) n) k s * A k i) := by
    rw [← mul_assoc, transition_cancel (grouped_nonneg w c), mul_mul_mul_comm, within_cancel]
  unfold MW.avg
  simp_rw [Finset.mul_sum, he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : c i with
  | none => simp [part,hi]
  | some k =>
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [part,hi]
    · intro j _ hj
      simp [part,hi,Ne.symm hj]

private theorem shift_iff (k : Bin d) (s t : State) :
    shift k t = s ↔ shift k (prev k s) = s ∧ t = prev k s := by
  constructor
  · intro h
    subst s
    simp [prev_shift]
  · rintro ⟨h,rfl⟩
    exact h

/-- Multiplying the backward expectation by its forward mass recovers exactly
the product-law integral on that endpoint, including unreachable endpoints. -/
theorem backward_mass (w : Weights C) (c : Fin C → Option (Bin d))
    (n : ℕ) (s : State) (f : (Fin n → Fin C) → ℝ) :
    table (grouped w c) n s * backward w c n s f =
      Prefix.pathMean w n (fun x => if finish c n x = some s then f x else 0) := by
  induction n generalizing s with
  | zero =>
    by_cases hs : s = (0,0)
    · subst s
      simp [table, backward, Prefix.pathMean, finish]
    · simp [table, hs, Ne.symm hs, backward, Prefix.pathMean, finish]
  | succ n ih =>
    rw [backward, step_cancel, Prefix.pathMean_succ]
    refine congrArg (MW.avg w) (funext fun i => ?_)
    cases hi : c i with
    | none => simp [finish, hi, Prefix.pathMean]
    | some k =>
      simp only [Option.elim_some,source]
      split
      · next he =>
        rw [ih]
        refine congrArg (Prefix.pathMean w n) (funext fun x => ?_)
        rw [finish,Fin.cons_zero,Fin.tail_cons,hi]
        cases hx : finish c n x <;> simp [shift_iff,he]
      · next he =>
        rw [zero_mul, Prefix.pathMean]
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [finish,Fin.cons_zero,Fin.tail_cons,hi]
        cases hx : finish c n x <;> simp [shift_iff,he]

end
end MinimaxTesting.Convolution
