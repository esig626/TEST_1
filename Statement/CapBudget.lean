import Statement
import Statement.CapRun

/-! Explicit cap at every categorical choice, including every iteration. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.Cap
open Prefix MinimaxTesting.Convolution
noncomputable section
universe u

def attempts (K N n : ℕ) := Prefix.width (K * (N * (2*n+2)))

theorem attempts_bound {K : ℕ} (hk : 0 < K) (N n : ℕ) :
    (1:ℝ)/K + ((N*(2*n+2) : ℕ) : ℝ)/2^attempts K N n ≤ 2/(K:ℝ) := by
  have h : (K:ℝ) * ((N*(2*n+2) : ℕ) : ℝ) ≤ (2:ℝ)^attempts K N n := by
    rw [← Nat.cast_mul]
    exact (width_bounds _).1
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have hu : ((N*(2*n+2) : ℕ) : ℝ)/2^attempts K N n ≤ (1:ℝ)/K := by
    rw [div_le_div_iff₀ (by positivity) hk',one_mul,mul_comm]
    exact h
  exact (add_le_add le_rfl hu).trans_eq (by ring)

variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

/-- The survival factors are defined even for nonintegral scales. Their
interpretation as actual sampling probabilities requires the integer identities. -/
theorem capped (b K : ℕ) (hk : 0 < K) (i j : Fin M) (hij : i ≠ j)
    (h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (e : Pairs M → Code M (depth n M b)) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E (base n M) (e p)) (tolerance n M b) (a p))
    (D W : ℕ) :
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
    0 < P.mass ∧ 1 - run (draw P e R D W (base n M)) next cost
      (fun y => good E P.mass η (y/N)) N (MW.start hm) 0 ≤ 2 / (K:ℝ) := by
  intro hm hq η N P G next cost R
  have hb := budget E b K hk i j hij h e ha
  have hp : 0 < P.mass := hb.2.1
  have hz : Decodes P e (base n M) := fun _ _ _ => rfl
  exact ⟨hp, (failure P e (base_mem E.n_pos hm) hz hp next cost
    (fun y => good E P.mass η (y/N)) R D W N (MW.start hm) 0 hb.2.2.2).trans
      (attempts_bound hk N n)⟩

end
end MinimaxTesting.Cap
