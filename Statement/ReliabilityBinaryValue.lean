import Statement
import Statement.ReliabilityCost
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite binary experiment with observed reliability level and hidden mixing weights.
The reference law is the equal mixture of the two one-observation laws. -/

set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting.Reliability
noncomputable section

variable {d : ℕ}

def bitProb (p : ℝ) (c b : Fin 2) : ℝ := if b = c then 1 - p else p

theorem bitProb_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1/2)) (c b : Fin 2) :
    0 ≤ bitProb p c b := by
  unfold bitProb
  split
  · linarith [hp.2]
  · exact hp.1

theorem sum_bitProb (p : ℝ) (c : Fin 2) : ∑ b, bitProb p c b = 1 := by
  fin_cases c <;> simp [bitProb, Fin.sum_univ_two]

variable (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)) (w : Weights d)

/-- Draw level i with probability wᵢ, then transmit c with crossover probability rᵢ. -/
def binary : Experiment (Fin d × Fin 2) 2 2 where
  n_pos := by decide
  M_ge_two := by decide
  R c := ⟨∑ x : Fin d × Fin 2, ENNReal.ofReal (w.val x.1 * bitProb (r x.1) c x.2) •
      Measure.dirac x, by
    constructor
    simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      mul_nonneg (w.nonnegative _) (bitProb_nonneg (hr _) _ _)), Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_bitProb, mul_one, w.sum_one, ENNReal.ofReal_one]⟩

theorem binary_mass (c : Fin 2) (x : Fin d × Fin 2) :
    ((binary r hr w).R c : Measure (Fin d × Fin 2)).real {x} =
      w.val x.1 * bitProb (r x.1) c x.2 := by
  simp [measureReal_def, binary, sum_apply, smul_apply, Pi.single_apply,
    ENNReal.toReal_ofReal (mul_nonneg (w.nonnegative x.1) (bitProb_nonneg (hr x.1) c x.2))]

variable (E : Experiment (Fin d × Fin 2) 2 2)

def mean : Measure (Fin d × Fin 2) :=
  ∑ c, ENNReal.ofReal (1/2) • (E.R c : Measure (Fin d × Fin 2))

instance mean_prob : IsProbabilityMeasure (mean E) := by
  constructor
  simp only [mean, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, Fin.sum_univ_two]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem ac_mean (c : Fin 2) : (E.R c : Measure (Fin d × Fin 2)) ≪ mean E := by
  intro s hs
  rw [mean, sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)] at hs
  have h := hs c (Finset.mem_univ _)
  rw [smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<1/2)).ne'

theorem binary_mean (x : Fin d × Fin 2) : (mean (binary r hr w)).real {x} = w.val x.1 / 2 := by
  unfold mean
  rw [measureReal_def, sum_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),
    ← measureReal_def, binary_mass, Fin.sum_univ_two]
  obtain ⟨i,b⟩ := x
  fin_cases b <;> simp [bitProb] <;> ring

def likelihood (x : Fin d × Fin 2) (c : Fin 2) : ℝ :=
  ((E.R c : Measure (Fin d × Fin 2)).rnDeriv (mean E) x).toReal

/-- At positive-mass observations the normalized likelihood does not depend on the weights. -/
theorem binary_likelihood (x : Fin d × Fin 2) (hx : w.val x.1 ≠ 0) :
    likelihood (binary r hr w) x = fun c => 2 * bitProb (r x.1) c x.2 := by
  funext c
  have h := Measure.setIntegral_toReal_rnDeriv (ac_mean (binary r hr w) c) {x}
  rw [integral_singleton, smul_eq_mul, binary_mean, binary_mass] at h
  apply mul_left_cancel₀ (div_ne_zero hx (by norm_num : (2:ℝ) ≠ 0))
  rw [likelihood, h]
  ring

abbrev Query (d : ℕ) := (Fin d × Fin 2) → (Fin 2 → ℝ) → ℝ

def value (q : Query d) : ℝ := ∫ x, q x (likelihood E x) ∂mean E

def coeff (q : Query d) (i : Fin d) : ℝ :=
  ∑ b : Fin 2, q (i,b) (fun c => 2 * bitProb (r i) c b) / 2

/-- Arbitrary real-valued one-observation queries are linear in the hidden weights.
This also holds when some levels have zero probability. -/
theorem binary_value (q : Query d) :
    value (binary r hr w) q = ∑ i, w.val i * coeff r q i := by
  rw [value, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul, binary_mean]
  by_cases h : w.val i = 0
  · simp [h]
  · rw [binary_likelihood r hr w (i,b) h]
    ring

end
end MinimaxTesting.Reliability
