import Statement
import Statement.ResourceSchedule
import Statement.Registers
import Statement.TableAssembly

/-! Compare the measured counters and integer widths with the polynomial
schedule. These are guarantees in the specified arithmetic and oracle model. -/
set_option autoImplicit false
namespace MinimaxTesting.Resource.Input
open Prefix

def total (a : Input) :=
  a.s + a.d + a.J + a.B + a.N + a.R + a.calls + a.randomBits + a.slots +
    a.operandBits + a.units + a.work + a.store

def allBudgets (a : Input) :=
  a.total + a.simultaneous.total + a.pilot.total + a.M^2 * (Pilot.bits a.n a.M a.b + 2)

theorem pTotal : Poly size total := by
  have h := (((((ps.add pd).add pj).add pB).add pN).add pR).add pCalls
  have e := ((h.add pRandom).add pSlots).add pOperand
  exact ((e.add pUnits).add pWork).add pStore

theorem pAll : Poly size allBudgets := by
  have h := (pTotal.add (pTotal.comp (a := simultaneous) pSimultaneous)).add
    (pTotal.comp (a := pilot) pPilot)
  have bits := ((Poly.const _ 4).mul pm).bits.add ((pn.pow 2).add pb)
  exact h.add ((pm.pow 2).mul (bits.add (Poly.const _ 2)))

theorem growth :
    ∃ k : ℕ, ∀ γ : ℝ, 0 < γ → ∀ e : Bool, ∀ n b K Q : ℕ,
      let M := Realization.size e γ n
      allBudgets ⟨n,M,b,K,Q⟩ ≤ (n+M+b+K+Q+2)^k := by
  obtain ⟨k,hk⟩ := pAll
  exact ⟨k,fun γ _ e n b K Q => hk ⟨n,Realization.size e γ n,b,K,Q⟩⟩

def Limits (a : Input) : Prop :=
  let Z := Work.Register.baseBits a.L (width (a.J+1)) (width a.M) a.n a.d a.N
  Work.Register.factor a.M a.Q ≤ 2^a.L ∧
  Z * (4*(a.M+2)^2) < a.trialBits ∧
  Work.Register.width a.L a.N ≤ a.accumulatorBits ∧
  Work.Register.Count.stepOps a.M a.Q ≤ a.gain ∧
  a.M*(a.M-1)*(2*a.U) + a.N*(a.n*(width (a.d+2)*(a.M-2))) = a.calls ∧
  a.N*(2*a.n+2)*a.B*a.R = a.randomBits

theorem limits (a : Input) : Limits a := by
  unfold Limits
  intro Z
  refine ⟨?_,?_,?_,Work.Register.Count.stepOps_le _ _,rfl,rfl⟩
  · exact_mod_cast (width_bounds (Work.Register.factor a.M a.Q)).1
  · have hx : Z ≤ a.L*(a.N+1)+a.B := by
      unfold Z Work.Register.baseBits
      apply max_le
      · exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.le_add_right _ _)
      · refine le_trans ?_ (Nat.le_add_left _ _)
        unfold B Counts.bitBound
        have h := Nat.mul_le_mul_left (width a.M) (Nat.le_add_right a.n 2)
        omega
    unfold trialBits
    rw [Nat.mul_comm Z, Nat.add_comm 1]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hx)
  · unfold Work.Register.width accumulatorBits
    have h := Nat.div_le_self (a.N*(a.N+1)) 2
    gcongr

def Preparation (a : Input) (A : Pairs a.M → ℕ → ℕ) : Prop :=
  let f := fun i j => Table.schedule a.M a.d a.n (A (i,j))
  let t := Table.assemble a.M a.d a.n a.J A
  let c := ∑ i, ∑ j ∈ Finset.univ.erase i, (f i j).calls
  let w := ∑ i, ∑ j ∈ Finset.univ.erase i, (f i j).writes
  let v := ∑ i, ∑ j ∈ Finset.univ.erase i, (f i j).steps
  c + a.N*(a.n*(width (a.d+2)*(a.M-2))) = a.calls ∧
  w + a.M^2*(a.V+1) ≤ a.slots ∧
  2*v + t.muls + t.adds ≤ a.setup

theorem preparation (a : Input) (A : Pairs a.M → ℕ → ℕ) : Preparation a A := by
  unfold Preparation
  intro f t c w v
  obtain ⟨hc,hw,hv⟩ := Table.costs a.M a.d a.n A
  obtain ⟨hm,ha⟩ := Table.extra a.M a.d a.n a.J A
  have hq : a.M*(a.M-1) ≤ a.M^2 := by rw [sq]; gcongr; omega
  unfold c w v f t
  rw [hc,hw,hv,hm,ha]
  refine ⟨rfl,?_,?_⟩
  · have h := Nat.mul_le_mul_right (3*a.U + (a.n+1)*a.V) hq
    unfold slots U V at *
    linarith only [h, Nat.zero_le (a.n*a.d),Nat.zero_le a.n,
      Nat.zero_le (a.M^2)]
  · have h := Nat.mul_le_mul_right (a.n*a.V*a.U) hq
    have h' := Nat.mul_le_mul_right a.V hq
    unfold setup slots U V at *
    linarith only [h,h',Nat.zero_le (a.n*a.d),Nat.zero_le (a.M^2*a.n*(a.n*a.d+1)^2),
      Nat.zero_le (a.M^2*(a.d+1)^2),Nat.zero_le a.n,Nat.zero_le a.s,Nat.zero_le a.M]

def Measured : Prop :=
  (∀ a : Input, ∀ A : Pairs a.M → ℕ → ℕ, a.Preparation A) ∧
  (∀ a : Input, a.Limits) ∧ Poly size allBudgets ∧
  ∃ k : ℕ, ∀ γ : ℝ, 0 < γ → ∀ e : Bool, ∀ n b K Q : ℕ,
    let M := Realization.size e γ n
    allBudgets ⟨n,M,b,K,Q⟩ ≤ (n+M+b+K+Q+2)^k

theorem measured : Measured := ⟨preparation,limits,pAll,growth⟩

end MinimaxTesting.Resource.Input
