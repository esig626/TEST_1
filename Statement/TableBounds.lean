import Statement
import Statement.TablePowers

/-! Individual powers, intermediate products, and every prefix of a terminal
or pooled scan fit the same inclusive integer limit as the full totals. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution Counts
open Prefix (Pairs Proposal)

variable {M J n d D b s : ℕ}

def ScaleBounds (M J n b : ℕ) : Prop :=
  (∀ i (hi : i ≤ n), (powers M n).out[i] ≤ M^n) ∧
    ∀ i : Fin (b+1),
      let u := (powers J b).out[i.val]
      let v := (powers (J+1) b).out[i.val]
      let w := (powers (J+1) b).out[b-i.val]
      u ≤ (J+1)^b ∧ v ≤ (J+1)^b ∧ u*w ≤ (J+1)^b ∧
      (scales M J n b).out[i.val] ≤ M^n*(J+1)^b

theorem scale_bounds (hm : 0 < M) (J n b : ℕ) : ScaleBounds M J n b := by
  constructor
  · intro i hi
    rw [powers_eq _ _ _ hi]
    exact Nat.pow_le_pow_right hm hi
  intro i u v w
  have hi := Nat.le_of_lt_succ i.isLt
  have hv : v ≤ (J+1)^b := (powers_eq _ _ _ hi).trans_le
    (Nat.pow_le_pow_right (Nat.succ_pos _) hi)
  have hl := Nat.pow_le_pow_left (Nat.le_succ J) i.val
  have hu : u ≤ v := by
    unfold u v
    rw [powers_eq _ _ _ hi,powers_eq _ _ _ hi]
    exact hl
  have hprod : J^i.val * (J+1)^(b-i.val) ≤ (J+1)^b := by
    refine (Nat.mul_le_mul_right _ hl).trans_eq ?_
    rw [← pow_add,Nat.add_sub_of_le hi]
  refine ⟨hu.trans hv,hv,?_,?_⟩
  · unfold u w
    rw [powers_eq _ _ _ hi,powers_eq _ _ _ (Nat.sub_le _ _)]
    exact hprod
  · rw [scales_read]
    exact Nat.mul_le_mul_left _ hprod

theorem EndSpec.prefix {g : Prepared d n} {p : Bin d → ℝ} (h : EndSpec g D J M p)
    (i : ℕ) (hi : i ≤ slots (n*d)) :
    (sumUp g.terminal.get i hi).out ≤ terminalDenom D J n d * M^n := by
  have he : (sumUp g.terminal.get (slots (n*d)) le_rfl).out = ∑ x, g.weight x := by
    rw [sumUp_eq]
    exact (finProdFinEquiv.sum_comp g.terminal.get).symm
  exact (sumUp_le _ hi le_rfl).trans (he.trans_le (h.sum.trans_le h.le))

theorem PoolSpec.prefix {Q : Pool M d n} {P : Proposal n M ((d+2)^M)}
    {e : Pairs M → Prefix.Code M d} {A : Pairs M → ℕ → ℕ}
    (h : PoolSpec Q P e A s J) (i : ℕ) (hi : i ≤ M*M) :
    (sumUp (fun j => ((Q.pairs.get j).map Prepared.total).getD 0) i hi).out ≤
      2^bitBound s J M n d := by
  let f := fun j => ((Q.pairs.get j).map Prepared.total).getD 0
  have he : (sumUp f (M*M) le_rfl).out = ∑ p, Q.weight p := by
    rw [sumUp_eq]
    exact (finProdFinEquiv.sum_comp f).symm
  exact (sumUp_le _ hi le_rfl).trans (he.trans_le (h.sum.trans_le h.le))

theorem stage_bounds (hm : 0 < M) (hn : 0 < n) (d s J : ℕ) :
    let T := terminalDenom (denom s ((d+2)^M)) J n d * M^n
    M^n*(J+1)^(n*d) ≤ T ∧ T ≤ 2^bitBound s J M n d := by
  refine ⟨?_,(bits s J d hm hn).2.2.1⟩
  rw [Nat.mul_comm (M^n)]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (pow_pos (denom_pos _ _) _))

end MinimaxTesting.Table
