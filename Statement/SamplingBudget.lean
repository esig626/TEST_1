import Statement
import Statement.SamplingBits
import Statement.SamplingScale

/-! Parameter choices using only n, M, a one-observation scale and confidence. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.Prefix
open MinimaxTesting.Convolution
noncomputable section
universe u

def granularity (M : ℕ) := 440*M^3

theorem granularity_pos {M : ℕ} (hM : 0 < M) : 0 < granularity M := by
  unfold granularity
  positivity

theorem granularity_bound {M : ℕ} (hM : 0 < M) :
    440 * (M:ℝ)^3 * (1/(granularity M:ℝ)) ≤ 1 := by
  have he : (granularity M:ℝ) = 440 * (M:ℝ)^3 := by simp [granularity]
  rw [← he, one_div, mul_inv_cancel₀ (by exact_mod_cast (granularity_pos hM).ne')]

def depth (n M b : ℕ) :=
  n * granularity M * levelBits n M b (granularity M)

def base (n M : ℕ) := Power.ratio (n * granularity M)

def tolerance (n M b : ℕ) :=
  (1/2:ℝ)^answerBits n M b (granularity M) (depth n M b)

theorem base_mem {n M : ℕ} (hn : 0 < n) (hm : 0 < M) : base n M ∈ Set.Icc (0:ℝ) 1 :=
  (Power.grid_budget (Nat.mul_pos hn (granularity_pos hm)) n 0).1

theorem tolerance_pos (n M b : ℕ) : 0 ≤ tolerance n M b := by
  unfold tolerance
  positivity

variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

theorem budget (b K : ℕ) (hk : 0 < K) (i j : Fin M) (hij : i ≠ j)
    (h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (e : Pairs M → Code M (depth n M b)) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E (base n M) (e p)) (tolerance n M b) (a p)) :
    let hm : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two
    let hq := granularity_pos hm
    let η := 1/(granularity M:ℝ)
    let N := steps M (granularity M) K
    let P := approx E (base_mem E.n_pos hm) e (tolerance_pos n M b) ha
    let G := MW.roundGain hm hq
    let next := fun w z => MW.step w (G w z) (MW.roundGain_nonneg hm hq w z)
      (η^2/M) (by have := (MW.resolution hq).1; positivity)
    let cost := fun w z => MW.avg w (G w z)
    0 < N ∧ 0 < P.mass ∧ (∑ p, pairWeight P e (base n M) p) = P.mass ∧
      run (drawPair P e (base n M)) next cost (fun y => ¬good E P.mass η (y/N))
        N (MW.start hm) 0 ≤ 1 / (K:ℝ) := by
  have hm := Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two
  have hq := granularity_pos hm
  have hl := scale_lower E i j hij h
  have hA := lt_of_lt_of_le (by positivity) hl
  have hb := grid_bits (M := M) E.n_pos hq hl
  have hn := steps_bound hm hq hk
  have hs := sampler E (base_mem E.n_pos hm) e (tolerance_pos n M b) ha
    (MW.resolution hq) (granularity_bound hm) hA hb.2.1 (answer_bits hq hl) hb.2.2 hm
    (MW.roundGain hm hq) (MW.roundGain_nonneg hm hq)
    (MW.roundGain_le hm hq) (MW.roundGain_error hm hq) _ hn.1 hn.2.1
  exact ⟨hn.1,hs.1,hs.2.1,hs.2.2.trans hn.2.2⟩

end
end MinimaxTesting.Prefix
