import Statement.Theorem4.Target
import Statement.Theorem4.Atoms

/-! Realise a finite table of weights as a law on the common observation space. -/
set_option autoImplicit false

open MeasureTheory Filter
open scoped Classical ENNReal

namespace MinimaxTesting.Theorem4.Atoms
noncomputable section
universe u v
variable {X : Type u} [MeasurableSpace X] {ι : Type v} [Fintype ι]

def table (e : ι ↪ X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ProbabilityMeasure X :=
  ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (e i), by
    constructor
    simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hs, ENNReal.ofReal_one]⟩

variable [MeasurableSingletonClass X]

theorem mass_table (e : ι ↪ X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (i : ι) : mass (table e w hw hs) (e i) = w i := by
  change ((∑ j, ENNReal.ofReal (w j) • Measure.dirac (e j)) {e i}).toReal = w i
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply]
  rw [Finset.sum_eq_single i]
  · simp [ENNReal.toReal_ofReal (hw i)]
  · intro j _ hji
    have hx : e j ∉ ({e i} : Set X) := fun h => hji (e.injective h)
    rw [Set.indicator_of_notMem hx, mul_zero]
  · simp

theorem mass_table_outside (e : ι ↪ X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : X) (hx : x ∉ Set.range e) : mass (table e w hw hs) x = 0 := by
  change ((∑ j, ENNReal.ofReal (w j) • Measure.dirac (e j)) {x}).toReal = 0
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply]
  rw [Finset.sum_eq_zero, ENNReal.toReal_zero]
  intro j _
  have hj : e j ∉ ({x} : Set X) := fun h => hx ⟨j, h⟩
  rw [Set.indicator_of_notMem hj, mul_zero]

theorem query_table [Countable X] (e : ι ↪ X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) :
    (∫⁻ x, g (densities (table e w hw hs) (table e v hv ht) x)
      ∂((table e w hw hs : Measure X) + (table e v hv ht : Measure X))) =
      ∑ i, term g (w i) (v i) := by
  rw [query_eq, tsum_eq_sum (s := Finset.univ.map e), Finset.sum_map]
  · simp only [mass_table]
  intro x hx
  have hout : x ∉ Set.range e := by
    rintro ⟨i, rfl⟩
    exact hx (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  rw [mass_table_outside e w hw hs x hout, mass_table_outside e v hv ht x hout]
  simp [term]

theorem range_mass (e : ι ↪ X) (Q : ProbabilityMeasure X) :
    (Q : Measure X).real (Set.range e) = ∑ i, mass Q (e i) := by
  rw [Set.range_eq_iUnion]
  refine measureReal_iUnion_fintype ?_ (fun i => measurableSet_singleton (e i))
  intro i j hij
  exact Set.disjoint_singleton_left.mpr (fun h => hij (e.injective h))

theorem sum_mass_le (e : ι ↪ X) (Q : ProbabilityMeasure X) :
    (∑ i, mass Q (e i)) ≤ 1 := by
  rw [← range_mass]
  exact measureReal_le_one

theorem mass_outside_eq_zero (e : ι ↪ X) (Q : ProbabilityMeasure X)
    (hsum : ∑ i, mass Q (e i) = 1) (x : X) (hx : x ∉ Set.range e) :
    mass Q x = 0 := by
  have h : (Q : Measure X).real ({x} ∪ Set.range e) ≤ 1 := measureReal_le_one
  rw [measureReal_union (Set.disjoint_singleton_left.mpr hx)
    (Set.finite_range e).measurableSet, range_mass, hsum] at h
  change mass Q x + 1 ≤ 1 at h
  exact le_antisymm (le_of_add_le_add_right (by simpa only [zero_add] using h :
    mass Q x + 1 ≤ 0 + 1)) (mass_nonneg Q x)

end
end MinimaxTesting.Theorem4.Atoms
