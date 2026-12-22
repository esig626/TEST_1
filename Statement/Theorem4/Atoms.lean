import Statement.Theorem4.Target
import Statement.Imports.LinearArithmetic

/-! Exact evaluation and reference events for discrete witness laws. -/
set_option autoImplicit false
open MeasureTheory Filter
open scoped Classical ENNReal

namespace MinimaxTesting.Theorem4.Atoms
noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {n : ℕ}

def mass (R : ProbabilityMeasure X) (x : X) : ℝ := (R : Measure X).real {x}

theorem mass_nonneg (R : ProbabilityMeasure X) (x : X) : 0 ≤ mass R x :=
  measureReal_nonneg

def point (r q : ℝ) : ℝ≥0∞ × ℝ≥0∞ :=
  (ENNReal.ofReal (r / (r + q)), ENNReal.ofReal (q / (r + q)))

def term (g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) (r q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r + q) * g (point r q)

theorem term_zero (g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) {q : ℝ} (hq : 0 ≤ q) :
    term g 0 q = ENNReal.ofReal q * g (0, 1) := by
  rcases hq.eq_or_lt with h | h
  · subst q
    simp [term]
  · simp [term, point, div_self h.ne']

/-- A site with Q-mass r v contributes linearly in r, even for infinite replies. -/
theorem term_ratio (g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) {r v : ℝ} (hr : 0 ≤ r) :
    term g r (r * v) = ENNReal.ofReal r * term g 1 v := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [term]
  · have he : r + r * v = r * (1 + v) := by rw [mul_add, mul_one]
    have hd : r / (r * (1 + v)) = 1 / (1 + v) := by
      simpa only [mul_one] using mul_div_mul_left 1 (1 + v) h.ne'
    simp only [term, point, he, ENNReal.ofReal_mul h.le, hd,
      mul_div_mul_left v (1 + v) h.ne', mul_assoc]

variable [MeasurableSingletonClass X]

private theorem atom_deriv {R μ : Measure X} [IsFiniteMeasure R] [IsFiniteMeasure μ]
    (hr : R ≪ μ) (x : X) (hx : 0 < μ.real {x}) :
    R.rnDeriv μ x = ENNReal.ofReal (R.real {x} / μ.real {x}) := by
  have h : μ {x} ≠ 0 := (ENNReal.toReal_ne_zero.mp hx.ne').1
  rw [ENNReal.ofReal_div_of_pos hx, ofReal_measureReal, ofReal_measureReal,
    ENNReal.eq_div_iff h (measure_ne_top _ _), mul_comm]
  rw [← lintegral_singleton, ← withDensity_apply _ (measurableSet_singleton x),
    Measure.withDensity_rnDeriv_eq R μ hr]

theorem densities_eq (R Q : ProbabilityMeasure X) (x : X)
    (hx : 0 < mass R x + mass Q x) :
    densities R Q x = point (mass R x) (mass Q x) := by
  let μ := (R : Measure X) + (Q : Measure X)
  have hr : (R : Measure X) ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right _
  have hq : (Q : Measure X) ≪ μ := by
    unfold μ
    rw [add_comm]
    exact Measure.AbsolutelyContinuous.rfl.add_right _
  have he : μ.real {x} = mass R x + mass Q x := measureReal_add_apply
  have hμ : 0 < μ.real {x} := he.symm ▸ hx
  unfold densities point
  dsimp only
  rw [atom_deriv hr x hμ, atom_deriv hq x hμ, he]
  rfl

theorem query_eq [Countable X] (R Q : ProbabilityMeasure X)
    (g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) :
    (∫⁻ x, g (densities R Q x) ∂((R : Measure X) + (Q : Measure X))) =
      ∑' x, term g (mass R x) (mass Q x) := by
  rw [lintegral_countable']
  refine tsum_congr fun x => ?_
  have he : ENNReal.ofReal (mass R x + mass Q x) =
      ((R : Measure X) + (Q : Measure X)) {x} := by
    unfold mass
    rw [← measureReal_add_apply, ofReal_measureReal]
  unfold term
  rw [mul_comm, ← he]
  by_cases hx : 0 < mass R x + mass Q x
  · rw [densities_eq R Q x hx]
  · rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hx), zero_mul, zero_mul]

def event (R Q : ProbabilityMeasure X) (t : ℝ) (x : Sample X n) : Prop :=
  (∃ i, (densities R Q (x i)).1 = 0) ∨
    ((∀ i, (densities R Q (x i)).2 ≠ 0) ∧
    (∑ i : Fin n, Real.log ((densities R Q (x i)).1.toReal /
      (densities R Q (x i)).2.toReal)) ≤ t)

/-- The log threshold is closed. A missing Q atom makes both sides false. -/
theorem event_iff (R Q : ProbabilityMeasure X) (t : ℝ) (x : Sample X n)
    (hr : ∀ i, 0 < mass R (x i)) :
    event R Q t x ↔
      Real.exp (-t) * (∏ i, mass R (x i)) ≤ ∏ i, mass Q (x i) := by
  have hs (i : Fin n) : 0 < mass R (x i) + mass Q (x i) :=
    add_pos_of_pos_of_nonneg (hr i) (mass_nonneg _ _)
  have hd (i : Fin n) := densities_eq R Q (x i) (hs i)
  have hr' (i : Fin n) : (densities R Q (x i)).1 ≠ 0 := by
    rw [hd i]
    exact ENNReal.ofReal_ne_zero_iff.mpr (div_pos (hr i) (hs i))
  have hnr : ¬ ∃ i, (densities R Q (x i)).1 = 0 := fun ⟨i, h⟩ => hr' i h
  unfold event
  rw [or_iff_right hnr]
  by_cases hq : ∀ i, 0 < mass Q (x i)
  · have hq' (i : Fin n) : (densities R Q (x i)).2 ≠ 0 := by
      rw [hd i]
      exact ENNReal.ofReal_ne_zero_iff.mpr (div_pos (hq i) (hs i))
    have he (i : Fin n) : (densities R Q (x i)).1.toReal /
        (densities R Q (x i)).2.toReal = mass R (x i) / mass Q (x i) := by
      rw [hd i]
      simp only [point, ENNReal.toReal_ofReal (div_pos (hr i) (hs i)).le,
        ENNReal.toReal_ofReal (div_pos (hq i) (hs i)).le, div_div_div_cancel_right₀ (hs i).ne']
    rw [and_iff_right hq', ← Real.exp_le_exp, Real.exp_sum, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _)]
    simp_rw [he, Real.exp_log (div_pos (hr _) (hq _))]
    rw [Finset.prod_div_distrib, div_le_iff₀ (Finset.prod_pos (fun i _ => hq i))]
  · obtain ⟨i, hi⟩ := not_forall.mp hq
    have hzi : mass Q (x i) = 0 := le_antisymm (not_lt.mp hi) (mass_nonneg _ _)
    have hqd : (densities R Q (x i)).2 = 0 := by simp [hd i, point, hzi]
    have hz : (∏ j, mass Q (x j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hzi
    have hp := mul_pos (Real.exp_pos (-t))
      (Finset.prod_pos (s := Finset.univ) fun j _ => hr j)
    rw [hz]
    exact iff_of_false (fun H => H.1 i hqd) hp.not_ge

theorem original_eq [Countable X] (n : ℕ) (γ : ℝ) (R Q : ProbabilityMeasure X) :
    original n γ R Q = (Measure.pi (fun _ : Fin n => (R : Measure X))).real
      {x : Sample X n | Real.exp (-((n : ℝ) * γ - Real.log n)) *
        (∏ i, mass R (x i)) ≤ ∏ i, mass Q (x i)} := by
  have hr : ∀ᵐ x ∂(R : Measure X), 0 < mass R x :=
    ae_iff_of_countable.mpr fun x hx => ENNReal.toReal_pos hx (measure_ne_top _ _)
  have h : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => (R : Measure X))), ∀ i, 0 < mass R (x i) :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => (R : Measure X)) i).quasiMeasurePreserving.ae hr
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [h] with x hx
  exact event_iff R Q ((n : ℝ) * γ - Real.log n) x hx

theorem original_ratios [Countable X] (n : ℕ) (γ : ℝ) (R Q : ProbabilityMeasure X) :
    original n γ R Q = (Measure.pi (fun _ : Fin n => (R : Measure X))).real
      {x : Sample X n | Real.exp (-((n : ℝ) * γ - Real.log n)) ≤
        ∏ i, mass Q (x i) / mass R (x i)} := by
  rw [original_eq]
  have hr : ∀ᵐ x ∂(R : Measure X), 0 < mass R x :=
    ae_iff_of_countable.mpr fun x hx => ENNReal.toReal_pos hx (measure_ne_top _ _)
  have h : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => (R : Measure X))), ∀ i, 0 < mass R (x i) :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => (R : Measure X)) i).quasiMeasurePreserving.ae hr
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [h] with x hx
  simp only [Set.mem_setOf_eq, Finset.prod_div_distrib,
    le_div_iff₀ (Finset.prod_pos (s := Finset.univ) fun i _ => hx i)]

end
end MinimaxTesting.Theorem4.Atoms
