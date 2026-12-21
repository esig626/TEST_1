import Statement
import Statement.BitRun

/-! A uniform law on a finite number of fair bits realizes the entire
statistical guarantee, with an explicit rejection outcome. -/
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace MinimaxTesting.Cap
open Prefix Counts Tapes
noncomputable section
universe u

def tapes (H B R : ℕ) := Fintype.card (Bits H B R)

def fair (H B R : ℕ) : Weights (tapes H B R) :=
  MW.start (show 0 < tapes H B R by unfold tapes; rw [Tapes.size]; positivity)

def observed {B H : ℕ} (t : Tapes.Tree ℝ B H) (R : ℕ)
    (j : Fin (tapes H B R)) : Option ℝ :=
  (t.run ((Fintype.equivFin (Bits H B R)).symm j)).1

theorem tape_reports {R B H : ℕ} {F : (ℝ → ℝ) → ℝ}
    (t : Tapes.Tree ℝ B H) (ht : ∀ g, t.capped R g = F g) :
    Reports F (fair H B R) (observed t R) := by
  intro g
  let e := (Fintype.equivFin (Bits H B R)).symm
  let f := fun x : Bits H B R => reward g (t.run x).1
  have he (y : Option ℝ) : payoff g y = reward g y := by cases y <;> rfl
  rw [← ht g,← Tapes.run_mean]
  simp only [MW.avg,fair,MW.start,observed,he]
  change (∑ j, (Fintype.card (Bits H B R):ℝ)⁻¹ * f (e j)) = mean f
  rw [← Finset.mul_sum, e.sum_comp f, mean,div_eq_mul_inv,mul_comm]

variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

theorem bit_cell (b L : ℕ) (hl : 0 < L) (i j : Fin M) (hij : i ≠ j)
    (h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (e : Pairs M → Code M (depth n M b)) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E (base n M) (e p)) (tolerance n M b) (a p))
    (hd : ∀ p : Pairs M, p.1 ≠ p.2 →
      Dyadic (precision n M b) ((depth n M b+2)^M) (a p)) :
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
          (corrected P.mass η N)) := by
  intro K hm hq η N P G next cost R J s d D W F ok B H
  have hk : 0 < K := AllCells.budget_pos hl E.n_pos E.M_ge_two
  have ht := finite_bits E b K hk i j hij h e ha hd
  have hp : 0 < P.mass := ht.1
  have hr : Rows P e s J := ht.2.1
  have hf : Realizes R B H F :=
    realize_run (Nat.mul_pos E.n_pos hq) hp hr next cost R N (MW.start hm) 0
  obtain ⟨t,hf⟩ := hf
  have ho := tape_reports t hf
  refine ⟨t,run_bits t,hf,ho,report_valid ho ok (corrected P.mass η N) (fun _ hx => hx.1) ?_⟩
  unfold F
  rw [terminal_event]
  exact ht.2.2.2

end
end MinimaxTesting.Cap
