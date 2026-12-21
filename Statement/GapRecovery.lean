import Statement.GapRates

/-!
What can be recovered from every entry of the exact optimized mixture table?
The obstruction allows arbitrary maps, with no restrictions on precision or work.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped ENNReal
open MinimaxTesting.Realization

namespace MinimaxTesting.Gap

noncomputable section

universe u

abbrev Table := ℕ → ℕ → ℝ

def success (A : Family) (γ : ℝ) (n : ℕ) : ℝ :=
  1 - risk A n ⌈Real.exp (n * γ)⌉₊

/-- Even an extended real prediction of just one of the two limiting rates
cannot be correct for every family whose true success exponent exists. -/
theorem scalar_obstruction (γ : ℝ) (hγ : 0 < γ) (T : Table → ℝ≥0∞) :
    ∃ A : Family, ∃ r : ℝ, exponent (success A γ) r ∧ T (mixture A) ≠ ENNReal.ofReal r := by
  obtain ⟨A, B, _, heq, h⟩ := sharp_gap
  obtain ⟨ha, hb, _⟩ := (h γ hγ).1
  by_cases ht : T (mixture A) = ENNReal.ofReal γ
  · refine ⟨B, γ / 2, hb, ?_⟩
    rw [← show mixture A = mixture B from funext fun n => funext (heq n), ht]
    exact (ENNReal.ofReal_lt_ofReal_iff hγ).mpr (by linarith : γ / 2 < γ) |>.ne'
  · exact ⟨A, γ, ha, ht⟩

/-- No universal estimate of the success sequence from the scalar table
preserves even the finite limiting exponents. -/
theorem sequence_obstruction (γ : ℝ) (hγ : 0 < γ) (T : Table → ℕ → ℝ) :
    ∃ A : Family, ∃ r : ℝ, exponent (success A γ) r ∧ ¬ exponent (T (mixture A)) r := by
  obtain ⟨A, B, _, heq, h⟩ := sharp_gap
  obtain ⟨ha, hb, _⟩ := (h γ hγ).1
  by_cases ht : exponent (T (mixture A)) γ
  · refine ⟨B, γ / 2, hb, ?_⟩
    rw [← show mixture A = mixture B from funext fun n => funext (heq n)]
    intro h'
    have he := tendsto_nhds_unique ht.2 h'.2
    linarith
  · exact ⟨A, γ, ha, ht⟩

/-- A valid converse at a given row may come from any space and experiment. -/
def valid (n M : ℕ) (v : ℝ) : Prop :=
  ∃ (X : Type u) (_ : MeasurableSpace X) (E : Experiment X n M),
    0 ≤ v ∧ v ≤ E.minimaxRisk

theorem subexponential_success (m : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => Real.log (m n) / n) atTop (𝓝 0)) (v : ℕ → ℝ)
    (hv : ∀ᶠ n in atTop, valid.{u} n (m n) (v n)) :
    exponent (fun n => 1 - v n) 0 := by
  have h : ∀ᶠ n in atTop,
      0 < (m n : ℝ) ∧ (m n : ℝ)⁻¹ ≤ 1 - v n ∧ 1 - v n ≤ 1 := by
    filter_upwards [hv] with n hn
    obtain ⟨X, ms, E, h₀, h₁⟩ := hn
    have hM := E.M_ge_two
    exact ⟨by exact_mod_cast (show 0 < m n by omega),
      le_sub_comm.mp (h₁.trans (Realization.ceiling E)), sub_le_self _ h₀⟩
  refine ⟨h.mono fun _ hi => (inv_pos.mpr hi.1).trans_le hi.2.1, ?_⟩
  refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze' hm ?_ ?_
  · filter_upwards [h] with n hn
    have hp := (inv_pos.mpr hn.1).trans_le hn.2.1
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le hn.2.2)) (Nat.cast_nonneg _)
  · filter_upwards [h] with n hn
    have hlog := Real.log_le_log (inv_pos.mpr hn.1) hn.2.1
    rw [Real.log_inv] at hlog
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem linear_success (γ : ℝ) (hγ : 0 < γ) (v : ℕ → ℝ)
    (hv : ∀ᶠ n in atTop, valid.{u} n ⌈(n : ℝ) * γ⌉₊ (v n)) :
    exponent (fun n => 1 - v n) 0 :=
  subexponential_success _ (linear_rate hγ) v hv

/-- Joint replay target for the pointwise comparison, both laws and the exact
information restriction. The lower bounds in the last conjunct are arbitrary. -/
theorem recovery :
    (∃ A B : Family,
      (∀ n M hn hM, Matched (A n M hn hM) (B n M hn hM)) ∧
      (∀ n M, mixture A n M = mixture B n M) ∧
      ∀ γ : ℝ, 0 < γ →
        limits A B (fun n => ⌈Real.exp (n * γ)⌉₊) γ ∧
        limits A B (fun n => ⌈(n : ℝ) * γ⌉₊) 0) ∧
    (∀ γ : ℝ, 0 < γ → ∀ T : Table → ℝ≥0∞,
      ∃ A : Family, ∃ r : ℝ, exponent (success A γ) r ∧ T (mixture A) ≠ ENNReal.ofReal r) ∧
    (∀ γ : ℝ, 0 < γ → ∀ T : Table → ℕ → ℝ,
      ∃ A : Family, ∃ r : ℝ, exponent (success A γ) r ∧ ¬ exponent (T (mixture A)) r) ∧
    (∀ m : ℕ → ℕ, Tendsto (fun n : ℕ => Real.log (m n) / n) atTop (𝓝 0) →
      ∀ v : ℕ → ℝ, (∀ᶠ n in atTop, valid.{u} n (m n) (v n)) →
        exponent (fun n => 1 - v n) 0) ∧
    (∀ γ : ℝ, 0 < γ → ∀ v : ℕ → ℝ,
      (∀ᶠ n in atTop, valid.{u} n ⌈(n : ℝ) * γ⌉₊ (v n)) →
        exponent (fun n => 1 - v n) 0) :=
  ⟨sharp_gap, scalar_obstruction, sequence_obstruction, subexponential_success, linear_success⟩

end

end MinimaxTesting.Gap
