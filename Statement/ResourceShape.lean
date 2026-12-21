import Statement
import Statement.ResourcePoly
import Statement.DirectBudget
import Statement.PilotScreen
import Statement.RegisterBounds

/-! Sizes for the positive-pair program. K is inverse failure probability
up to a factor two, Q is inverse optimizer accuracy and b is a bit length.
None of these quantities is held fixed in the polynomial assertions. -/
set_option autoImplicit false
namespace MinimaxTesting.Resource
open Prefix

structure Input where
  n : ℕ
  M : ℕ
  b : ℕ
  K : ℕ
  Q : ℕ

namespace Input

def size (a : Input) := a.n + a.M + a.b + a.K + a.Q
def J (a : Input) := a.n*a.Q
def d (a : Input) := Cap.levels a.n a.M a.b a.Q
def s (a : Input) := Cap.digits a.n a.M a.b a.Q
def N (a : Input) := steps a.M a.Q a.K
def R (a : Input) := Cap.attempts a.K a.N a.n
def H (a : Input) := a.N * (2*a.n+2)
def B (a : Input) := Counts.bitBound a.s a.J a.M a.n a.d
def L (a : Input) := width (Work.Register.factor a.M a.Q)
def U (a : Input) := (a.d+1)^2
def V (a : Input) := (a.n*a.d+1)^2
def jBits (a : Input) := width (a.d+2)*a.M

theorem pn : Poly size n := Poly.input fun a => by unfold size; omega
theorem pm : Poly size M := Poly.input fun a => by unfold size; omega
theorem pb : Poly size b := Poly.input fun a => by unfold size; omega
theorem pk : Poly size K := Poly.input fun a => by unfold size; omega
theorem pq : Poly size Q := Poly.input fun a => by unfold size; omega
theorem pj : Poly size J := pn.mul pq

theorem pLevel : Poly size (fun a => levelBits a.n a.M a.b a.Q) :=
  (pq.bits.add (pm.bits.mul (pn.add (Poly.const _ 2)))).add (pb.mul pn)
theorem pd : Poly size d := pj.mul pLevel
theorem pIndex : Poly size jBits := (pd.add (Poly.const _ 2)).bits.mul pm
theorem ps : Poly size s :=
  ((((Poly.const _ 6).mul pn).bits).add pIndex).add pLevel
theorem pN : Poly size N :=
  ((pm.pow 2).mul (pq.pow 3)).add (((Poly.const _ 2).mul pk).mul (pq.pow 2))
theorem pH : Poly size H := pN.mul (((Poly.const _ 2).mul pn).add (Poly.const _ 2))
theorem pR : Poly size R := (pk.mul pH).bits
theorem pB : Poly size B :=
  (((Poly.const _ 1).add (((ps.add (Poly.const _ 2)).add pIndex).mul pn)).add
    ((pj.add (Poly.const _ 1)).bits.mul (pn.mul pd))).add
    (pm.bits.mul (pn.add (Poly.const _ 2)))
theorem pL : Poly size L :=
  (((Poly.const _ 2).mul (pm.pow 2)).mul (pq.pow 4)).bits
theorem pU : Poly size U := (pd.add (Poly.const _ 1)).pow 2
theorem pV : Poly size V := ((pn.mul pd).add (Poly.const _ 1)).pow 2

/-- Choose a grid and a summable confidence allowance.
Q can be increased by any additional positive precision request. -/
def simultaneous (a : Input) : Input :=
  ⟨a.n,a.M,a.b,AllCells.budget a.K a.n a.M,granularity a.M + a.Q⟩

def pilot (a : Input) : Input :=
  {a.simultaneous with b := Pilot.bits a.n a.M a.b}

theorem pBudget : Poly size (fun a => AllCells.budget a.K a.n a.M) :=
  (((((Poly.const _ 2).mul pk).mul pn).mul (pn.add (Poly.const _ 1))).mul pm).mul
    (pm.add (Poly.const _ 1))

theorem pGrid : Poly size (fun a => granularity a.M + a.Q) :=
  ((Poly.const _ 440).mul (pm.pow 3)).add pq

theorem pSimultaneous : Poly size (fun a => size a.simultaneous) :=
  (((pn.add pm).add pb).add pBudget).add pGrid

theorem pPilot : Poly size (fun a => size a.pilot) :=
  (((pn.add pm).add (((Poly.const _ 4).mul pm).bits.add ((pn.pow 2).add pb))).add pBudget).add pGrid

end Input
end MinimaxTesting.Resource
