import Statement
import Statement.OrderTests
import Statement.PilotLimits
import Statement.WorkDeliver
import Statement.RadixCost
import Statement.ResourcePay
import Statement.Short
import Statement.PilotJoint

/-! Equality-sensitive sample tests, screening, direct estimates, integer
execution on fair tapes, polynomial bounds for the specified schedules. -/
set_option autoImplicit false
set_option synthInstance.maxSize 512
open MeasureTheory Filter Topology
open scoped Classical
namespace MinimaxTesting
noncomputable section
universe u

namespace Experiment

def OrderClaims : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M)
    (μ : ProbabilityMeasure X) (_hμ : ∀ i, (E.R i : Measure X) ≪ (μ : Measure X)),
    (∀ k, orderFraction k * E.minimaxRisk ≤ E.orderConverse μ k ∧
      E.orderConverse μ k ≤ E.minimaxRisk ∧
      1 - E.orderConverse μ k ≤ (1 - E.minimaxRisk)^orderFraction k ∧
      1 - E.orderConverse μ k ≤ (M:ℝ)^((k:ℝ)+2)⁻¹ * (1-E.minimaxRisk)) ∧
    Tendsto (E.orderConverse μ) atTop (𝓝 E.minimaxRisk) ∧
    (⨆ k, E.orderConverse μ k) = E.minimaxRisk ∧
    ∀ ε : ℝ, (E.minimaxRisk ≤ ε ↔ ∀ k, E.orderConverse μ k ≤ ε) ∧
      (1-ε ≤ E.minimaxRisk ↔ ∀ k, orderFraction k * (1-ε) ≤ E.orderConverse μ k)

end Experiment

namespace Pilot
open Transfer FourierTests

def ScreenClaims : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M)
    (s : ℕ) (a : Fin M → Fin M → ℝ)
    (_ha : ∀ i j, i ≠ j → |a i j - E.letterOverlap E.meanLaw i j| ≤ radius n M s),
    (∀ i j, i ≠ j → 2 * radius n M s < a i j →
      (1/2:ℝ)^bits n M s ≤ E.letterOverlap E.meanLaw i j) ∧
    (quiet (n := n) s a →
      E.minimaxRisk < tiny n * (1/2:ℝ)^s ∧
      Screened.{u} n M E.minimaxRisk E.mixtureConverse 0 ∧
      (∀ ε : ℝ, (1/2:ℝ)^s ≤ ε → (1/2:ℝ)^s ≤ 1-ε →
        E.minimaxRisk ≤ ε ∧ ¬1-ε ≤ E.minimaxRisk))

end Pilot

namespace Pilot
open Transfer FourierTests Realization

def GridClaims : Prop :=
  ∀ {r b y : ℕ → ℕ → ℝ}
    (_h : ∀ᶠ n in atTop, ∀ M ≥ 2, Screened.{u} n M (r n M) (b n M) (y n M)),
    AllCells.BothGrids r b y

end Pilot

namespace Cap
open Prefix Counts Tapes

def AccuracyClaims : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)
    (b K Q : ℕ) (hk : 0 < K) (hq : granularity M ≤ Q)
    (i j : Fin M) (hij : i ≠ j)
    (h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (e : Pairs M → Code M (levels n M b Q)) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E (Power.ratio (n*Q)) (e p)) ((1/2:ℝ)^digits n M b Q) (a p))
    (hd : ∀ p : Pairs M, p.1 ≠ p.2 →
      Dyadic (digits n M b Q) ((levels n M b Q+2)^M) (a p)),
    let hm : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two
    let hQ := lt_of_lt_of_le (granularity_pos hm) hq
    let η := 1/(Q:ℝ)
    let N := steps M Q K
    let R := attempts K N n
    let H := N*(2*n+2)
    let J := n*Q
    let s := digits n M b Q
    let d := levels n M b Q
    let D := denom s ((d+2)^M)
    let W := terminalDenom D J n d
    let B := bitBound s J M n d
    let hβ := (Power.grid_budget (Nat.mul_pos E.n_pos hQ) n 0).1
    let P := approx E hβ e (delta_nonneg s) ha
    let G := MW.roundGain hm hQ
    let next := fun w z => MW.step w (G w z) (MW.roundGain_nonneg hm hQ w z)
      (η^2/M) (by have := (MW.resolution hQ).1; positivity)
    let cost := fun w z => MW.avg w (G w z)
    let F := terminal (draw P e R D W (Power.ratio J)) next cost N (MW.start hm) 0
    let ok := fun y => precise E P.mass η (y/N)
    0 < N ∧ 0 < P.mass ∧ Rows P e s J ∧
    ∃ t : Tapes.Tree ℝ B H,
      (∀ x : Bits H B R, (t.run x).2 ≤ H*B*R) ∧
      (∀ g, t.capped R g = F g) ∧
      Reports F (fair H B R) (observed t R) ∧
      (∑ k ∈ bad ok (observed t R), (fair H B R).val k) ≤ 2/(K:ℝ)

end Cap

namespace Interval
open MinimaxTesting.Convolution Counts Tapes

def PairClaims : Prop :=
  ∀ {d n s M : ℕ} {z : ℕ → ℝ} {A : ℕ → ℕ}
    (w : Weights ((d+2)^M)) (hz : Prefix.close w ((1/2:ℝ)^s) z)
    (_ha : ∀ j ≤ (d+2)^M, A j ≤ 2^s ∧ z j = (A j:ℝ) / 2^s)
    {e : Prefix.Code M d} {i j : Fin M} (_ho : Ordered e i j) (J : ℕ) (_hn : 0 < n),
    PairLaw A s J n e i j (Prefix.law w (delta_nonneg s) hz)

end Interval

namespace Work
open Prefix Counts Tapes Cap

def ProgramClaims : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)
    (b K Q : ℕ) (hk : 0 < K) (hq : granularity M ≤ Q)
    (i j : Fin M) (hij : i ≠ j)
    (h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (e : Pairs M → Code M (levels n M b Q)) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E (Power.ratio (n*Q)) (e p)) ((1/2:ℝ)^digits n M b Q) (a p))
    (ho : ∀ p : Pairs M, p.1 ≠ p.2 → Convolution.Ordered (e p) p.1 p.2)
    (hd : ∀ p : Pairs M, p.1 ≠ p.2 →
      Dyadic (digits n M b Q) ((levels n M b Q+2)^M) (a p)),
    let hm : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two
    let hQ := lt_of_lt_of_le (granularity_pos hm) hq
    let η := 1/(Q:ℝ)
    let N := steps M Q K
    let R := attempts K N n
    let H := N*(2*n+2)
    let J := n*Q
    let s := digits n M b Q
    let d := levels n M b Q
    let D := denom s ((d+2)^M)
    let W := terminalDenom D J n d
    let B := bitBound s J M n d
    let hβ := (Power.grid_budget (Nat.mul_pos E.n_pos hQ) n 0).1
    let P := approx E hβ e (delta_nonneg s) ha
    let G := MW.roundGain hm hQ
    let next := fun w z => MW.step w (G w z) (MW.roundGain_nonneg hm hQ w z)
      (η^2/M) (by have := (MW.resolution hQ).1; positivity)
    let cost := fun w z => MW.avg w (G w z)
    let F := Cap.terminal (Cap.draw P e R D W (Power.ratio J)) next cost N (MW.start hm) 0
    let ok := fun y => precise E P.mass η (y/N)
    let A := fun p => Interval.digits s (a p)
    let pool := (Table.assemble M d n J A).out
    let run := program (B := B) (R := R) Q J e A pool N
    let valid := fun x => Cap.valid ok ((run x).1.map value)
    0 < N ∧ 0 < P.mass ∧
    Fintype.card (Input n B R N) = 2^(H*B*R) ∧
    (∀ x, (run x).2 ≤ N * (n * (Prefix.width (d+2) * (M-2)))) ∧
    (∀ f, mean (fun x => reward f ((run x).1.map value)) = F f) ∧
    (∀ u : Register M, fraction (payout pool.mass W N Q u) =
      corrected P.mass η N (value u)) ∧
    1 - ((Finset.univ.filter fun x => valid x).card:ℝ) / 2^(H*B*R) ≤ 2/(K:ℝ)

end Work


theorem execution :
    Experiment.OrderClaims.{u} ∧ Pilot.ScreenClaims.{u} ∧ Pilot.GridClaims.{u} ∧
    Cap.AccuracyClaims.{u} ∧ Interval.PairClaims ∧ Table.Assembly.{u} ∧
    Work.ProgramClaims.{u} ∧ Work.Register.Guarantees ∧ Work.Radix.Guarantees ∧
    Resource.Input.Measured ∧ Resource.Input.Payment ∧ Work.Short.Guarantees ∧ Pilot.Joint.{u} :=
  ⟨Experiment.order_tests, Pilot.screen, Pilot.screened_grids, Cap.accurate_tree,
    Interval.pair_law, Table.assembly, Work.deliver, Work.Register.guarantees,
    Work.Radix.guarantees, Resource.Input.measured, Resource.Input.payment,
    Work.Short.guarantees, Pilot.joint⟩

end
end MinimaxTesting
