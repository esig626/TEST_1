import Statement
import Statement.PathCounter
import Statement.ResourcePay

/-! Charge the table once. Reserve the full tape before the run and count
payout arithmetic only on a completed run. Units are those of the individual
circuits, with one extra unit per loop test and per initial weight. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Path
open Prefix (Pairs)
open Register.Count
variable (a : Resource.Input)

def bill (T : ℕ) (u : Register a.M) : (ℕ × ℕ) × ℕ :=
  let l := mul (input a.Q) (input u.num)
  let r := mul (mul (input 44) (input a.N)) (input u.den)
  let x := mul (input T) (sub l r)
  let y := mul (mul (mul (mul (input 2) (input a.W)) (input a.N)) (input a.Q)) (input u.den)
  ((x.1,y.1),x.2+y.2)

theorem bill_spec (T : ℕ) (u : Register a.M) :
    bill a T u = (payout T a.W a.N a.Q u,9) := rfl

def issue (T : ℕ) : Option (Register a.M) → Option (ℕ × ℕ) × ℕ
  | none => (none,0)
  | some u => let y := bill a T u; (some y.1,y.2)

theorem issue_spec (T : ℕ) (u : Option (Register a.M)) :
    (issue a T u).1 = u.map (payout T a.W a.N a.Q) ∧ (issue a T u).2 ≤ 9 := by
  cases u with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some v => exact ⟨rfl,le_rfl⟩

structure Ticket where
  answer : Option (ℕ × ℕ)
  calls : ℕ
  units : ℕ

def execute (A : Pairs a.M → ℕ → ℕ) (x : Input a.n a.B a.R a.N) : Ticket :=
  let f := fun i j => Table.schedule a.M a.d a.n (A (i,j))
  let t := Table.assemble a.M a.d a.n a.J A
  let c := ∑ i, ∑ j ∈ Finset.univ.erase i, (f i j).calls
  let w := ∑ i, ∑ j ∈ Finset.univ.erase i, (f i j).writes
  let v := ∑ i, ∑ j ∈ Finset.univ.erase i, (f i j).steps
  let r := run a t.out A a.N (init a.M) x
  let y := issue a t.out.mass r.1.1
  let h := c+r.1.2
  ⟨y.1,h,w+(2*v+t.muls+t.adds)+a.M+h+a.randomBits+r.2+y.2⟩

noncomputable def plain (A : Pairs a.M → ℕ → ℕ) :=
  let t := Table.assemble a.M a.d a.n a.J A
  program (B := a.B) (R := a.R) a.Q a.J (Radix.codes a.M a.d) A t.out a.N

def Capped (A : Pairs a.M → ℕ → ℕ) (x : Input a.n a.B a.R a.N) :=
  (plain a A x).2 ≤ a.N*(a.n*(Prefix.width (a.d+2)*(a.M-2)))

def Billed (A : Pairs a.M → ℕ → ℕ) (x : Input a.n a.B a.R a.N) : Prop :=
  let t := Table.assemble a.M a.d a.n a.J A
  let b := execute a A x
  b.answer = (plain a A x).1.map (payout t.out.mass a.W a.N a.Q) ∧
    b.calls ≤ a.calls ∧ b.units ≤ 2*a.units ∧ b.units*a.operandBits^2 ≤ 2*a.work

theorem billed (hm : 2 ≤ a.M) (A : Pairs a.M → ℕ → ℕ) (x : Input a.n a.B a.R a.N)
    (h : Capped a A x) : Billed a A x := by
  let t := Table.assemble a.M a.d a.n a.J A
  let r := run a t.out A a.N (init a.M) x
  have hs : r.1 = plain a A x ∧ r.2 ≤ a.N*(a.draw+a.decode+a.gain+1) :=
    run_spec a t.out A hm a.N _ x
  obtain ⟨hy,hp⟩ := issue_spec a t.out.mass r.1.1
  let f := fun i j => Table.schedule a.M a.d a.n (A (i,j))
  let c := ∑ i, ∑ j ∈ Finset.univ.erase i, (f i j).calls
  let w := ∑ i, ∑ j ∈ Finset.univ.erase i, (f i j).writes
  let v := ∑ i, ∑ j ∈ Finset.univ.erase i, (f i j).steps
  obtain ⟨hc,hw,hv⟩ := a.preparation A
  have hh : c+r.1.2 ≤ a.calls := by
    rw [hs.1,← hc]
    exact Nat.add_le_add_left h _
  have h₀ : a.slots + a.M ≤ a.setup := by unfold Resource.Input.setup; omega
  have h₁ : 9 ≤ a.operandBits := by unfold Resource.Input.operandBits; omega
  have h₂ : w ≤ a.slots := (Nat.le_add_right _ _).trans hw
  have h₃ : 2*v+t.muls+t.adds ≤ a.setup := hv
  have hu : (execute a A x).units ≤ 2*a.units := by
    change w+(2*v+t.muls+t.adds)+a.M+(c+r.1.2)+a.randomBits+r.2+
      (issue a t.out.mass r.1.1).2 ≤ _
    unfold Resource.Input.units
    have hr := hs.2
    omega
  refine ⟨hy.trans (by rw [hs.1]),hh,hu,?_⟩
  rw [Resource.Input.work, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hu

end MinimaxTesting.Work.Path
