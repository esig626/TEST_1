import Statement
import Statement.ResourceBounds
import Statement.WorkPay

/-! Bit bounds for the unreduced fraction returned by a completed run.
The program need never compute a real quotient. -/
set_option autoImplicit false
namespace MinimaxTesting.Resource.Input
open Prefix Counts

def W (a : Input) := terminalDenom (denom a.s ((a.d+2)^a.M)) a.J a.n a.d

def Paid (a : Input) (T : ℕ) (u : Work.Register a.M) : Prop :=
  let v := Work.payout T a.W a.N a.Q u
  let C := 2^a.operandBits
  a.Q * u.num < C ∧ 44 * a.N * u.den < C ∧
    v.1 < C ∧ 0 < v.2 ∧ v.2 < C

private theorem product {x y e f : ℕ} (hx : x ≤ 2^e) (hy : y ≤ 2^f) :
    x * y ≤ 2^(e+f) := by rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem paid (a : Input) (hm : 0 < a.M) (hn : 0 < a.n)
    (hq : 0 < a.Q) (ht : 0 < a.N)
    {T : ℕ} (hT : T ≤ 2^a.B) {u : Work.Register a.M}
    (hu : Work.Register.Safe a.Q a.N u) (hd : 0 < u.den) : a.Paid T u := by
  have hf := (limits a).1
  have hs := Work.Register.stored hm hq hf hu
  have hg := (limits a).2.2.1
  have h₁ : u.num ≤ 2^a.accumulatorBits :=
    hs.2.2.2.le.trans (Nat.pow_le_pow_right (by decide) hg)
  have h₂ : a.N * u.den ≤ 2^a.accumulatorBits := by
    rw [Nat.mul_comm]
    exact hs.2.2.1.le.trans (Nat.pow_le_pow_right (by decide) hg)
  have h₃ : a.Q ≤ 2^a.L := (Nat.le_mul_of_pos_left _ hm).trans
    ((Work.Register.factor_info hm hq).2.trans hf)
  have h₄ : 2*a.W ≤ 2^a.B :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := a.n+2) hm)).trans
      (bits a.s a.J a.d hm hn).2.2.2
  have hw : 0 < a.W := terminalDenom_pos (denom_pos _ _) _ _ _
  have inc {j k : ℕ} (h : j ≤ 2^k) (hl : k < a.operandBits) : j < 2^a.operandBits :=
    h.trans_lt (Nat.pow_lt_pow_right (by decide) hl)
  unfold Paid
  dsimp only [Work.payout]
  refine ⟨inc (product h₃ h₁) ?_,?_,?_,by positivity,?_⟩
  · unfold operandBits; omega
  · rw [Nat.mul_assoc]
    exact inc (product (by decide : 44 ≤ 2^6) h₂) (by unfold operandBits; omega)
  · apply lt_of_le_of_lt (Nat.mul_le_mul_left T (Nat.sub_le _ _))
    exact inc (product hT (product h₃ h₁)) (by unfold operandBits; omega)
  · rw [show 2*a.W*a.N*a.Q*u.den = 2*a.W*(a.Q*(a.N*u.den)) by ring]
    exact inc (product h₄ (product h₃ h₂)) (by unfold operandBits; omega)

def Payment : Prop :=
  ∀ a : Input, 0 < a.M → 0 < a.n → 0 < a.Q → 0 < a.N →
    ∀ (e : Pairs a.M → Code a.M a.d) (A : Pairs a.M → ℕ → ℕ)
      (pool : Table.Pool a.M a.d a.n), pool.mass ≤ 2^a.B →
    ∀ (x : Work.Input a.n a.B a.R a.N) (u : Work.Register a.M),
      (Work.program a.Q a.J e A pool a.N x).1 = some u → a.Paid pool.mass u

theorem payment : Payment := by
  intro a hm hn hq ht e A pool hpool x u hx
  obtain ⟨hu,hd⟩ := Work.Register.loop_positive hm hq (Work.raw pool A) a.J e x u hx
  exact paid a hm hn hq ht hpool hu hd

end MinimaxTesting.Resource.Input
