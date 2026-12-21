import Statement
import Statement.CapData

/-! Dyadic one-letter input, integer choice rows, exact rational optimizer data
and finite survival bound for every positive overlap cell. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.Cap
open Prefix Counts
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

def precision (n M b : ℕ) :=
  answerBits n M b (granularity M) (depth n M b)

theorem finite_bits (b K : ℕ) (hk : 0 < K) (i j : Fin M) (hij : i ≠ j)
    (h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (e : Pairs M → Code M (depth n M b)) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E (base n M) (e p)) (tolerance n M b) (a p))
    (hd : ∀ p : Pairs M, p.1 ≠ p.2 →
      Dyadic (precision n M b) ((depth n M b+2)^M) (a p)) :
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
    0 < P.mass ∧ Rows P e s J ∧
    (∀ p x, ∃ v : Fin M → ℕ, ∀ i,
      (v i : ℝ) = (((J+1)^(n*d) : ℕ) : ℝ) * P.z p x i ∧
      v i ≤ (J+1)^(n*d)*M^n) ∧
    1 - run (draw P e R D W (base n M)) next cost
      (fun y => good E P.mass η (y/N)) N (MW.start hm) 0 ≤ 2 / (K:ℝ) := by
  intro hm hq η N P G next cost R J s d D W
  have hj : 0 < J := Nat.mul_pos E.n_pos hq
  have hc := capped E b K hk i j hij h e ha D W
  exact ⟨hc.1,rows E (s := s) hj e ha hd, fun p x => word_data hj (e p) x,hc.2⟩

end
end MinimaxTesting.Cap
