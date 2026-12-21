import Statement
import Statement.PilotArray
import Statement.WorkDeliver
import Statement.RadixCost
import Statement.ResourcePay

/-! The finite law uses the actual payout pair, with zero on rejection.
The pilot comparison is performed before making a call to a bin oracle. -/
set_option autoImplicit false
set_option synthInstance.maxSize 512
open MeasureTheory
open scoped Classical
namespace MinimaxTesting.Pilot
open Prefix Counts Cap
noncomputable section
universe u

def active (a : Resource.Input) (z : Pairs a.M → ℕ → ℝ) : Output :=
  let e := Work.Radix.codes a.M a.d
  let A := fun p => Interval.digits a.s (z p)
  let pool := (Table.assemble a.M a.d a.n a.J A).out
  let run := Work.program (B := a.B) (R := a.R) a.Q a.J e A pool a.N
  pack (fun x => Option.elim (run x).1 0
    (fun u => Work.fraction (Work.payout pool.mass a.W a.N a.Q u)))

variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

def Replies (b Q : ℕ) (z : Pairs M → ℕ → ℝ) : Prop :=
  let e := Work.Radix.codes M (levels n M b Q)
  (∀ p, close (bins E (Power.ratio (n*Q)) (e p)) ((1/2:ℝ)^digits n M b Q) (z p)) ∧
  (∀ p : Pairs M, p.1 ≠ p.2 →
    Dyadic (digits n M b Q) ((levels n M b Q+2)^M) (z p))

theorem active_accept (b L Q : ℕ) (hl : 0 < L) (hq : granularity M ≤ Q)
    (i j : Fin M) (hij : i ≠ j) (h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (z : Pairs M → ℕ → ℝ) (hz : Replies E b Q z) :
    Accept.{u} L n M E.minimaxRisk E.mixtureConverse
      (active ⟨n,M,b,AllCells.budget L n M,Q⟩ z) := by
  let K := AllCells.budget L n M
  let a : Resource.Input := ⟨n,M,b,K,Q⟩
  let e := Work.Radix.codes M a.d
  let A := fun p => Interval.digits a.s (z p)
  let pool := (Table.assemble M a.d n a.J A).out
  let run := Work.program (B := a.B) (R := a.R) Q a.J e A pool a.N
  have hk := AllCells.budget_pos hl E.n_pos E.M_ge_two
  have ho := Work.Radix.ordered E.M_ge_two a.d
  have ht := Work.deliver E b K Q hk hq i j hij h e hz.1 ho hz.2
  obtain ⟨_,_,hc,_,_,hv,he⟩ := ht
  have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
  rw [Nat.cast_pow,Nat.cast_ofNat] at hc'
  rw [← hc'] at he
  refine accept_pack (fun x => Option.elim (run x).1 0
    (fun u => Work.fraction (Work.payout pool.mass a.W a.N Q u))) _ he ?_
  intro x hx
  change valid _ ((run x).1.map Work.value) at hx
  cases hh : (run x).1 with
  | none =>
    rw [hh] at hx
    exact False.elim hx
  | some u =>
    rw [hh] at hx
    simp only [Option.elim]
    have hy : Work.fraction (Work.payout pool.mass a.W a.N Q u) = _ := hv u
    rw [hy]
    exact ⟨_,hx.1.1,Or.inl rfl⟩

end
end MinimaxTesting.Pilot
