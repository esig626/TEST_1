import Statement
import Statement.ComputationBase
import Statement.CountsRounding
import Statement.BitCell

/-! Joint export for the one-letter oracle and finite random tapes.
This target proves probability and arithmetic identities. It does not bound
the runtime of evaluating an arbitrary integral or materializing a whole tree. -/
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace MinimaxTesting
noncomputable section
universe u v

namespace Cap
open Prefix Counts Tapes

def LawClaims : Prop :=
    ∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M)
      (b L : ℕ) (_hl : 0 < L) (i j : Fin M) (_hij : i ≠ j)
    (_h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (e : Pairs M → Code M (depth n M b)) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E (base n M) (e p)) (tolerance n M b) (a p))
    (_hd : ∀ p : Pairs M, p.1 ≠ p.2 →
      Dyadic (precision n M b) ((depth n M b+2)^M) (a p)),
    let K := AllCells.budget L n M
    let hm : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two
    let hq := granularity_pos hm
    let η := 1/(granularity M:ℝ)
    let N := steps M (granularity M) K
    let P := approx E (base_mem E.n_pos hm) e (tolerance_pos n M b) ha
    let G := MW.roundGain hm hq
    let next := fun w z => MW.step w (G w z) (MW.roundGain_nonneg hm hq w z)
      (η^2/M) (by have := (MW.resolution hq).1; positivity)
    let cost := fun w z => MW.avg w (G w z)
    let R := attempts K N n
    let J := n * granularity M
    let s := precision n M b
    let d := depth n M b
    let D := denom s ((d+2)^M)
    let W := terminalDenom D J n d
    let F := terminal (draw P e R D W (base n M)) next cost N (MW.start hm) 0
    let ok := fun y => good E P.mass η (y/N)
    ∃ (t : ℕ) (π : Weights t) (out : Fin t → Option ℝ),
      Reports F π out ∧ AllCells.ValidLaw.{u} L n M E.minimaxRisk E.mixtureConverse
        π (bad ok out) (fun k => Option.elim (out k) 0 (corrected P.mass η N))

def ExecutionClaims : Prop :=
    ∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M)
      (b L : ℕ) (_hl : 0 < L) (i j : Fin M) (_hij : i ≠ j)
    (_h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (e : Pairs M → Code M (depth n M b)) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E (base n M) (e p)) (tolerance n M b) (a p))
    (_hd : ∀ p : Pairs M, p.1 ≠ p.2 →
      Dyadic (precision n M b) ((depth n M b+2)^M) (a p)),
    let K := AllCells.budget L n M
    let hm : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two
    let hq := granularity_pos hm
    let η := 1/(granularity M:ℝ)
    let N := steps M (granularity M) K
    let P := approx E (base_mem E.n_pos hm) e (tolerance_pos n M b) ha
    let G := MW.roundGain hm hq
    let next := fun w z => MW.step w (G w z) (MW.roundGain_nonneg hm hq w z)
      (η^2/M) (by have := (MW.resolution hq).1; positivity)
    let cost := fun w z => MW.avg w (G w z)
    let R := attempts K N n
    let J := n * granularity M
    let s := precision n M b
    let d := depth n M b
    let D := denom s ((d+2)^M)
    let W := terminalDenom D J n d
    let F := terminal (draw P e R D W (base n M)) next cost N (MW.start hm) 0
    let ok := fun y => good E P.mass η (y/N)
    let B := bitBound s J M n d
    let H := N*(2*n+2)
    ∃ t : Tapes.Tree ℝ B H,
      (∀ x : Bits H B R, (t.run x).2 ≤ H*B*R) ∧
      (∀ g, t.capped R g = F g) ∧
      Reports F (fair H B R) (observed t R) ∧
      AllCells.ValidLaw.{u} L n M E.minimaxRisk E.mixtureConverse (fair H B R)
        (bad ok (observed t R)) (fun k => Option.elim (observed t R k) 0
          (corrected P.mass η N))

end Cap

theorem computation :
    SamplingClaims.{u} ∧ ArithmeticClaims.{u} ∧ Counts.Guarantees.{u} ∧
    Cap.TapeClaims ∧ Cap.BudgetClaims.{u} ∧ AllCells.Guarantees.{u,v} ∧
    Counts.Rounding ∧ AllCells.Coupling.{u} ∧ Tapes.Guarantees ∧
    (∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M) (L : ℕ),
      (∀ i j, i ≠ j → E.letterOverlap E.meanLaw i j = 0) →
      AllCells.ValidLaw.{u} L n M E.minimaxRisk E.mixtureConverse (MW.start (by decide : 0 < 1))
        ∅ (fun _ => 0)) ∧
    Cap.LawClaims.{u} ∧ Cap.ExecutionClaims.{u} := by
  obtain ⟨hs,ha,hc,ht,hb,hg⟩ := computation_base.{u,v}
  exact ⟨hs,ha,hc,ht,hb,hg,Counts.rounding,AllCells.coupling,Tapes.guarantees,
    Cap.silent,Cap.cell,Cap.bit_cell⟩

end
end MinimaxTesting
