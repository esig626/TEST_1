import Statement
import Statement.TableTerminal

/-! The terminal square and pair array can both be summed by a single scan. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution
open Prefix (Pairs)

variable {b d n M : ℕ} {α : Type}

theorem sum_state (d n : ℕ) (f : State → ℝ) :
    (∑ x : Bin (n*d), f (state x)) = ∑ t ∈ box d n, f t := by
  refine Finset.sum_bij (fun x _ => state x) (fun x _ => (covers n d _).mp ⟨x,rfl⟩)
    (fun x _ y _ h => ?_) (fun t ht => ?_) (fun _ _ => rfl)
  · exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  · obtain ⟨x,hx⟩ := (covers n d _).mpr ht
    exact ⟨x,Finset.mem_univ _,hx⟩

theorem collect_read (f : Fin b → Eval α) (r : ℕ) (h : r ≤ b) (i : ℕ) (hi : i < r) :
    (collect f r h).out[i] = (f ⟨i,hi.trans_le h⟩).out := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [collect]
    by_cases he : i = r
    · subst i
      exact Vector.getElem_push_eq
    · have hl : i < r := by omega
      exact (Vector.getElem_push_lt hl).trans (ih _ hl)

theorem sumUp_eq (f : Fin b → ℕ) (r : ℕ) (h : r ≤ b) :
    (sumUp f r h).out = ∑ i : Fin r, f (i.castLE h) := by
  induction r with
  | zero => simp [sumUp]
  | succ r ih =>
    rw [sumUp,Fin.sum_univ_castSucc]
    exact congrArg (fun a => a + f ⟨r,h⟩) (ih (Nat.le_of_succ_le h))

theorem sumUp_le (f : Fin b → ℕ) {i r : ℕ} (hi : i ≤ r) (hr : r ≤ b) :
    (sumUp f i (hi.trans hr)).out ≤ (sumUp f r hr).out := by
  induction r with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; exact le_rfl
  | succ r ih =>
    rcases hi.eq_or_lt with h | h
    · subst i
      exact le_rfl
    · rw [sumUp]
      exact (ih (Nat.le_of_lt_succ h) (Nat.le_of_succ_le hr)).trans (Nat.le_add_right _ _)

theorem finish_total (z : Vector ℕ (n*d+1)) (G : Cache d n) :
    let g := (finish z G).out
    (∑ x, g.weight x) = g.total := by
  let v := (tiles z G.rows[n]).out
  change (∑ x, read v x) = (sumUp v.get (slots (n*d)) le_rfl).out
  rw [sumUp_eq]
  exact finProdFinEquiv.sum_comp v.get

theorem get_eq (M d n J : ℕ) (A : Pairs M → ℕ → ℕ) (p : Pairs M) :
    (assemble M d n J A).out.get p =
      (entry (n := n) (d := d) (scales M J n (n*d)).out A p).out := by
  let z := (scales M J n (n*d)).out
  let f (i : Fin (M*M)) := entry (n := n) (d := d) z A (finProdFinEquiv.symm i)
  change (collect f (M*M) le_rfl).out[(finProdFinEquiv p).val] = _
  rw [collect_read]
  change (entry (n := n) (d := d) z A (finProdFinEquiv.symm (finProdFinEquiv p))).out = _
  rw [Equiv.symm_apply_apply]

theorem pool_sum (M d n J : ℕ) (A : Pairs M → ℕ → ℕ) :
    let Q := (assemble M d n J A).out
    (∑ p, Q.weight p) = Q.mass := by
  intro Q
  let f := fun i => ((Q.pairs.get i).map Prepared.total).getD 0
  change (∑ p, f (finProdFinEquiv p)) = (sumUp f (M*M) le_rfl).out
  rw [sumUp_eq]
  exact finProdFinEquiv.sum_comp f

end MinimaxTesting.Table
