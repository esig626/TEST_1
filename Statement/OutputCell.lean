import Statement
import Statement.OutputReport

/-! Complete finite output distributions, including the outcome none at rejection. -/
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace MinimaxTesting.Cap
open Prefix Counts
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

def corrected (A η : ℝ) (N : ℕ) (y : ℝ) := max 0 (A * (y/N) - 2 * (22 * η) * A)

theorem silent (L : ℕ) (h : ∀ i j, i ≠ j → E.letterOverlap E.meanLaw i j = 0) :
    AllCells.ValidLaw.{u} L n M E.minimaxRisk E.mixtureConverse (MW.start (by decide : 0 < 1))
      ∅ (fun _ => 0) := by
  have ha := (no_pair E h).2.1
  simp only [mul_zero,sub_zero,max_self] at ha
  exact ⟨by rw [Finset.sum_empty]; positivity, fun _ _ => ha⟩

theorem cell (b L : ℕ) (hl : 0 < L) (i j : Fin M) (hij : i ≠ j)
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
    ∃ (t : ℕ) (π : Weights t) (out : Fin t → Option ℝ),
      Reports F π out ∧ AllCells.ValidLaw.{u} L n M E.minimaxRisk E.mixtureConverse
        π (bad ok out) (fun k => Option.elim (out k) 0 (corrected P.mass η N)) := by
  intro K hm hq η N P G next cost R J s d D W F ok
  have hk : 0 < K := AllCells.budget_pos hl E.n_pos E.M_ge_two
  have ht := finite_bits E b K hk i j hij h e ha hd
  have hp : 0 < P.mass := ht.1
  have hβ := base_mem E.n_pos hm
  have hz : Convolution.Decodes P e (base n M) := fun _ _ _ => rfl
  have hf : Discrete F := terminal_discrete _ next cost
    (discrete_draw P e hβ hz hp R D W) N (MW.start hm) 0
  have hu : F (fun _ => 1) ≤ 1 :=
    terminal_bound next cost P e hβ hz hp R D W N (MW.start hm) 0
  obtain ⟨t,π,out,ho⟩ := report hf hu
  refine ⟨t,π,out,ho,report_valid ho ok (corrected P.mass η N) (fun _ hx => hx.1) ?_⟩
  unfold F
  rw [terminal_event]
  exact ht.2.2.2

end
end MinimaxTesting.Cap
