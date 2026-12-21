import Statement
import Statement.PathCharge
import Statement.PilotProgram

/-! The paid integer numerator and denominator, with pathwise resource
bounds, directly estimate the Fourier score of the given experiment. -/
set_option autoImplicit false
set_option synthInstance.maxSize 512
open MeasureTheory
open scoped Classical
namespace MinimaxTesting.Work.Path
open Prefix Counts Cap
noncomputable section
universe u

abbrev Tape (a : Resource.Input) := Input a.n a.B a.R a.N


def Constraint (a : Resource.Input) (A : Pairs a.M → ℕ → ℕ) : Prop :=
  ∀ x : Input a.n a.B a.R a.N, Billed a A x ∧
    ∀ p, (execute a A x).answer = some p →
      p.1 < 2^a.operandBits ∧ 0 < p.2 ∧ p.2 < 2^a.operandBits

theorem constrain (a : Resource.Input) (hm : 2 ≤ a.M) (hn : 0 < a.n)
    (hq : 0 < a.Q) (ht : 0 < a.N) (A : Pairs a.M → ℕ → ℕ)
    (hb : (Table.assemble a.M a.d a.n a.J A).out.mass ≤ 2^a.B)
    (h : ∀ x, Capped a A x) : Constraint a A := by
  intro x
  have ha := billed a hm A x (h x)
  refine ⟨ha,?_⟩
  intro p hp
  rw [ha.1] at hp
  cases he : (plain a A x).1 with
  | none => simp [he] at hp
  | some u =>
    rw [he,Option.map_some] at hp
    obtain rfl := Option.some.inj hp
    exact (Resource.Input.payment a (by omega) hn hq ht
      (Radix.codes a.M a.d) A _ hb x u he).2.2

variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

def Accurate (Q : ℕ) (y : ℝ) : Prop :=
  FourierTests.Approved.{u} n M E.minimaxRisk E.mixtureConverse y ∧
    E.direct (1/(Q:ℝ)) y

def Success (Q : ℕ) (t : Ticket) : Prop :=
  ∃ p, t.answer = some p ∧ Accurate E Q (fraction p)

def Delivered (b K Q : ℕ) (z : Pairs M → ℕ → ℝ) : Prop :=
  let a : Resource.Input := ⟨n,M,b,K,Q⟩
  let A := fun p => Interval.digits a.s (z p)
  Constraint a A ∧
    Fintype.card (Tape a) = 2^a.randomBits ∧
    ∃ v : Tape a → Prop,
      (1 - ((Finset.univ.filter v).card:ℝ) / (Fintype.card (Tape a):ℝ) ≤ 2/(K:ℝ)) ∧
      ∀ x, v x → Success E Q (execute a A x)

theorem delivered (b K Q : ℕ) (hk : 0 < K) (hq : granularity M ≤ Q)
    (i j : Fin M) (hij : i ≠ j) (h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (z : Pairs M → ℕ → ℝ) (hz : Pilot.Replies E b Q z) :
    Delivered E b K Q z := by
  let a : Resource.Input := ⟨n,M,b,K,Q⟩
  let e := Radix.codes M a.d
  let A := fun p => Interval.digits a.s (z p)
  let pool := (Table.assemble M a.d n a.J A).out
  have hm : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two
  have hp := lt_of_lt_of_le (granularity_pos hm) hq
  have ho := Radix.ordered E.M_ge_two a.d
  have hs := Table.approx_spec E (Nat.mul_pos E.n_pos hp) e hz.1 ho hz.2
  have ht := Work.deliver E b K Q hk hq i j hij h e hz.1 ho hz.2
  obtain ⟨hn,_,hc,hl,_,hv,he⟩ := ht
  have hb := constrain a E.M_ge_two E.n_pos hp hn A hs.le hl
  have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
  rw [Nat.cast_pow,Nat.cast_ofNat] at hc'
  rw [← hc'] at he
  refine ⟨hb,hc,_,he,?_⟩
  intro x hx
  change valid _ ((plain a A x).1.map value) at hx
  unfold Success
  rw [(hb x).1.1]
  cases hh : (plain a A x).1 with
  | none =>
    rw [hh] at hx
    exact False.elim hx
  | some u =>
    rw [hh] at hx
    refine ⟨_,rfl,?_⟩
    have hy : fraction (payout pool.mass a.W a.N Q u) = _ := hv u
    rw [hy]
    exact ⟨hx.1.1,hx.2⟩

end
end MinimaxTesting.Work.Path
