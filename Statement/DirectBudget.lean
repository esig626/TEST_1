import Statement
import Statement.DirectRisk
import Statement.BitCell

/-! Direct, tunable relative errors, including the probability of running
out of bits. The accuracy parameter is independent of the confidence. -/
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace MinimaxTesting.Cap
open Prefix Counts Tapes
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

def levels (n M b Q : ℕ) := n*Q*levelBits n M b Q
def digits (n M b Q : ℕ) := answerBits n M b Q (levels n M b Q)

theorem accurate_tree (b K Q : ℕ) (hk : 0 < K) (hq : granularity M ≤ Q)
    (i j : Fin M) (hij : i ≠ j)
    (h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (e : Pairs M → Code M (levels n M b Q)) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E (Power.ratio (n*Q)) (e p)) ((1/2:ℝ)^digits n M b Q) (a p))
    (hd : ∀ p : Pairs M, p.1 ≠ p.2 →
      Dyadic (digits n M b Q) ((levels n M b Q+2)^M) (a p)) :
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
      (∑ k ∈ bad ok (observed t R), (fair H B R).val k) ≤ 2/(K:ℝ) := by
  intro hm hQ η N R H J s d D W B hβ P G next cost F ok
  have hs : 440*(M:ℝ)^3 * η ≤ 1 := by
    rw [show η = 1/(Q:ℝ) from rfl, ← mul_div_assoc, mul_one,
      div_le_iff₀ (by positivity), one_mul]
    unfold granularity at hq
    exact_mod_cast hq
  have hl := scale_lower E i j hij h
  have hA := lt_of_lt_of_le (by positivity) hl
  have hb := grid_bits (M := M) E.n_pos hQ hl
  have hn := steps_bound hm hQ hk
  have hx := precise_sampler E hβ e (delta_nonneg s) ha
    (MW.resolution hQ) hs hA hb.2.1 (answer_bits hQ hl) hb.2.2 hm
    G (MW.roundGain_nonneg hm hQ)
    (MW.roundGain_le hm hQ) (MW.roundGain_error hm hQ) N hn.1 hn.2.1
  have hp : 0 < P.mass := hx.1
  have hz : Convolution.Decodes P e (Power.ratio J) := fun _ _ _ => rfl
  have hc := (failure P e hβ hz hp next cost ok R D W N (MW.start hm) 0
    (hx.2.2.trans hn.2.2)).trans (attempts_bound hk N n)
  have hj : 0 < J := Nat.mul_pos E.n_pos hQ
  have hr : Rows P e s J := rows E (s := s) hj e ha hd
  have ht : Realizes R B H F := realize_run hj hp hr next cost R N (MW.start hm) 0
  obtain ⟨t,ht⟩ := ht
  have ho := tape_reports t ht
  refine ⟨hn.1,hp,hr,t,run_bits t,ht,ho,?_⟩
  rw [report_bad ho ok]
  unfold F
  rw [terminal_event]
  exact hc

end
end MinimaxTesting.Cap
