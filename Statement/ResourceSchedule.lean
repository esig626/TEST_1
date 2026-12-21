import Statement
import Statement.ResourceShape
import Statement.RegisterCost

/-! Integer schedule estimates. A unit for a short row is one integer
prefix summand, including evaluation of the row weight. A unit for an
interior query includes access to the returned dyadic numerator. The costs
of evaluating the requested one-letter probabilities are external. -/
set_option autoImplicit false
namespace MinimaxTesting.Resource.Input
open Prefix

def calls (a : Input) := a.M*(a.M-1)*(2*a.U) + a.N*(a.n*(width (a.d+2)*(a.M-2)))
def randomBits (a : Input) := a.H*a.B*a.R

/-- An upper bound on table and scalar preparation using M² for the number
of ordered pairs. Each slot is an integer number or a single index. -/
def slots (a : Input) := a.M^2*(3*a.U+(a.n+2)*a.V+1) + 4*(a.n*a.d+1) + a.n + 1

def setup (a : Input) := a.slots + a.M^2*(2*a.n*a.V*a.U)
  + (a.n*a.d+1)*4 + a.n + a.s + a.M + 2

/-- Computing the total twice and each midpoint once by full scans
suffices even if no cumulative sums have been saved on short rows. -/
def scans (v : ℕ) := v * (2 + width v)
def draw (a : Input) := scans (a.M^2) + scans a.V + a.n*scans a.U
  + a.n*a.jBits + (2*a.n+2)*(a.R+1)

def decode (a : Input) := a.M*(a.n*(a.d+a.M+20))
def gain (a : Input) := 100*(a.M+1)^4*(width (a.M*a.Q^2)+1)

def trialBits (a : Input) :=
  1 + 4*(a.M+2)^2*(a.L*(a.N+1)+a.B)
def accumulatorBits (a : Input) :=
  a.L*(a.N*(a.N+1)+a.N+1)+1

def operandBits (a : Input) :=
  a.trialBits + a.accumulatorBits + a.B + a.jBits + a.s + a.L +
    width a.J + width a.N + width a.R + width a.slots + 16

def units (a : Input) :=
  a.setup + a.calls + a.N*(a.draw+a.decode+a.gain+1) + a.randomBits + a.operandBits
def work (a : Input) := a.units * a.operandBits^2
def store (a : Input) :=
  (a.slots + a.n*(a.jBits+2) + a.M + a.U + a.V + a.N + 1)*a.operandBits +
    a.randomBits

theorem pCalls : Poly size calls := by
  have h₁ : Poly size (fun a => a.M-1) := pm.mono fun _ => Nat.sub_le _ _
  have h₂ : Poly size (fun a => a.M-2) := pm.mono fun _ => Nat.sub_le _ _
  exact ((pm.mul h₁).mul ((Poly.const _ 2).mul pU)).add
    (pN.mul (pn.mul ((pd.add (Poly.const _ 2)).bits.mul h₂)))

theorem pRandom : Poly size randomBits := (pH.mul pB).mul pR

theorem pSlots : Poly size slots :=
  (((((pm.pow 2).mul ((((Poly.const _ 3).mul pU).add
    ((pn.add (Poly.const _ 2)).mul pV)).add (Poly.const _ 1))).add
    ((Poly.const _ 4).mul ((pn.mul pd).add (Poly.const _ 1)))).add pn).add (Poly.const _ 1))

theorem pSetup : Poly size setup := by
  have h := (pm.pow 2).mul (((((Poly.const _ 2).mul pn).mul pV).mul pU))
  have ht := ((pn.mul pd).add (Poly.const _ 1)).mul (Poly.const _ 4)
  exact (((((pSlots.add h).add ht).add pn).add ps).add pm).add (Poly.const _ 2)

theorem pScan {f : Input → ℕ} (hf : Poly size f) : Poly size (fun a => scans (f a)) :=
  hf.mul ((Poly.const _ 2).add hf.bits)

theorem pDraw : Poly size draw := by
  have h := (((pScan (pm.pow 2)).add (pScan pV)).add (pn.mul (pScan pU))).add (pn.mul pIndex)
  exact h.add ((((Poly.const _ 2).mul pn).add (Poly.const _ 2)).mul (pR.add (Poly.const _ 1)))

theorem pDecode : Poly size decode := pm.mul (pn.mul ((pd.add pm).add (Poly.const _ 20)))
theorem pGain : Poly size gain :=
  ((Poly.const _ 100).mul ((pm.add (Poly.const _ 1)).pow 4)).mul
    ((pm.mul (pq.pow 2)).bits.add (Poly.const _ 1))

theorem pTrial : Poly size trialBits :=
  (Poly.const _ 1).add (((Poly.const _ 4).mul ((pm.add (Poly.const _ 2)).pow 2)).mul
    ((pL.mul (pN.add (Poly.const _ 1))).add pB))

theorem pAcc : Poly size accumulatorBits :=
  (pL.mul (((pN.mul (pN.add (Poly.const _ 1))).add pN).add (Poly.const _ 1))).add (Poly.const _ 1)

theorem pOperand : Poly size operandBits := by
  have h := ((((pTrial.add pAcc).add pB).add pIndex).add ps).add pL
  exact ((((h.add pj.bits).add pN.bits).add pR.bits).add pSlots.bits).add (Poly.const _ 16)

theorem pUnits : Poly size units := by
  have h := pN.mul (((pDraw.add pDecode).add pGain).add (Poly.const _ 1))
  exact (((pSetup.add pCalls).add h).add pRandom).add pOperand

theorem pWork : Poly size work := pUnits.mul (pOperand.pow 2)
theorem pStore : Poly size store := by
  have h := (((pSlots.add (pn.mul (pIndex.add (Poly.const _ 2)))).add pm).add pU).add pV
  exact (((h.add pN).add (Poly.const _ 1)).mul pOperand).add pRandom

end MinimaxTesting.Resource.Input
