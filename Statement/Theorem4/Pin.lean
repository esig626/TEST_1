import Statement.Theorem4.Target
import Statement.Theorem4.Table
import Statement.Theorem4.Patterns
import Statement.Theorem4.Guard

/-! Individual labels that constrain the common auxiliary law. -/
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting.Theorem4.Pin
noncomputable section

open Atoms

universe u
variable {X : Type u} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
variable {n : ℕ} {γ a : ℝ}

private def accepted (a : ℝ) (R Q : ProbabilityMeasure X) : Set (Sample X n) :=
  {s | a^n * (∏ i, mass R (s i)) ≤ ∏ i, mass Q (s i)}

private theorem threshold (he : a^n = Real.exp (-((n : ℝ)*γ - Real.log n)))
    (R Q : ProbabilityMeasure X) :
    original n γ R Q = (Measure.pi (fun _ : Fin n => (R : Measure X))).real (accepted a R Q) := by
  rw [original_eq, ← he]
  rfl

private theorem failure (he : a^n = Real.exp (-((n : ℝ)*γ - Real.log n)))
    {R Q : ProbabilityMeasure X} (hs : 0.989 < original n γ R Q) :
    (Measure.pi (fun _ : Fin n => (R : Measure X))).real (accepted a R Q)ᶜ < 0.011 := by
  rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
    ← threshold he]
  linarith only [hs]

omit [Countable X] [MeasurableSingletonClass X] in
private theorem mass_const (R : ProbabilityMeasure X) (b : X) {A : Set (Sample X n)}
    (h : (fun _ => b) ∈ A) :
    mass R b ^ n ≤ (Measure.pi (fun _ : Fin n => (R : Measure X))).real A := by
  have hm := measureReal_mono (μ := Measure.pi (fun _ : Fin n => (R : Measure X)))
    (Set.singleton_subset_iff.mpr h)
  simpa only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_pow, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mass] using hm

omit [Countable X] [MeasurableSingletonClass X] in
private theorem const_iff (R Q : ProbabilityMeasure X) (x : X) :
    (fun _ => x) ∈ accepted (n := n) a R Q ↔ a ^ n * mass R x ^ n ≤ mass Q x ^ n := by
  simp [accepted]

/-- The Dirac label makes the prescribed bulk mass a necessary lower bound. -/
theorem bulk (hn : 2 ≤ n) (_ha : 0 < a)
    (he : a^n = Real.exp (-((n : ℝ)*γ - Real.log n)))
    (Q₀ : ProbabilityMeasure X) (o : X) (ho : mass Q₀ o = a) :
    ∃ R : ProbabilityMeasure X, 0.992 ≤ original n γ R Q₀ ∧
      ∀ Q : ProbabilityMeasure X, 0.989 < original n γ R Q → a ≤ mass Q o := by
  let R : ProbabilityMeasure X := ⟨Measure.dirac o, inferInstance⟩
  have hr : mass R o = 1 := by
    change ((Measure.dirac o) {o}).toReal = 1
    simp
  refine ⟨R, ?_, ?_⟩
  · rw [threshold he]
    have hm : (fun _ => o) ∈ accepted (n := n) a R Q₀ :=
      (const_iff R Q₀ o).mpr (by rw [hr, ho, one_pow, mul_one])
    exact le_trans (by rw [hr, one_pow]; norm_num) (mass_const R o hm)
  · intro Q hs
    have hm : (fun _ => o) ∈ accepted (n := n) a R Q := by
      by_contra h
      have hl := mass_const R o (A := (accepted (n := n) a R Q)ᶜ) h
      rw [hr, one_pow] at hl
      exact (by norm_num : ¬ (1 : ℝ) < 0.011) (hl.trans_lt (failure he hs))
    have hp := (const_iff R Q o).mp hm
    rw [hr, one_pow, mul_one] at hp
    exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (mass_nonneg _ _) hp

omit [Countable X] in
private theorem two_sites (x y : X) (hxy : x ≠ y) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ R : ProbabilityMeasure X, mass R x = 1-p ∧ mass R y = p := by
  let e : Bool ↪ X := ⟨fun b => if b then y else x, by
    intro i j
    cases i <;> cases j <;> simp [hxy, Ne.symm hxy]⟩
  let w : Bool → ℝ := fun b => if b then p else 1-p
  have hw (i : Bool) : 0 ≤ w i := by
    cases i
    · exact sub_nonneg.mpr hp'.le
    · exact hp.le
  have ht : ∑ i, w i = 1 := by
    rw [Fintype.sum_bool]
    exact add_sub_cancel _ _
  exact ⟨table e w hw ht, mass_table e w hw ht false, mass_table e w hw ht true⟩

omit [Countable X] [MeasurableSingletonClass X] in
private theorem once_iff (R Q : ProbabilityMeasure X) {x y : X}
    {s : Sample X n} {i : Fin n} (hi : s i = y) (h : ∀ j, j ≠ i → s j = x) :
    s ∈ accepted a R Q ↔
      a^n * mass R x^(n-1) * mass R y ≤ mass Q x^(n-1) * mass Q y := by
  change (a^n * (∏ j, mass R (s j)) ≤ ∏ j, mass Q (s j)) ↔ _
  rw [Patterns.prod_one (mass R) h, Patterns.prod_one (mass Q) h, hi, mul_assoc]

/-- The leaf label places exactly one leaf on the closed likelihood threshold.
Failure on every such sample would cost more than the allowed failure mass. -/
theorem leaf (hn : 2 ≤ n) (ha : 0 < a)
    (he : a^n = Real.exp (-((n : ℝ)*γ - Real.log n)))
    (Q₀ : ProbabilityMeasure X) (x y : X) (hxy : x ≠ y)
    (hz : a ≤ mass Q₀ x) (hy : 0 < mass Q₀ y)
    (ht : (n : ℝ) * mass Q₀ x^(n-1) * mass Q₀ y / a^n ∈ Set.Icc 0.02 0.105) :
    ∃ R : ProbabilityMeasure X, 0.992 ≤ original n γ R Q₀ ∧
      ∀ Q : ProbabilityMeasure X, 0.989 < original n γ R Q →
        mass Q₀ x^(n-1) * mass Q₀ y ≤ mass Q x^(n-1) * mass Q y := by
  obtain ⟨p, hp, hp', _, hb, hgood, hbad, hzero⟩ := Guard.exists_guard hn ha hz hy ht
  obtain ⟨R, hx, hr⟩ := two_sites x y hxy p hp hp'
  have hs : x ∉ ({y} : Set X) := hxy
  refine ⟨R, ?_, ?_⟩
  · rw [threshold he]
    have h₀ : (fun _ => x) ∈ accepted (n := n) a R Q₀ := by
      rw [const_iff, hx]
      exact hzero
    have h₁ (s : Sample X n) (i : Fin n) (hi : s i ∈ ({y} : Set X))
        (h : ∀ j, j ≠ i → s j = x) : s ∈ accepted a R Q₀ := by
      rw [once_iff R Q₀ (y := y) hi h, hx, hr, ← hb]
    rw [← hx, ← hr] at hgood
    exact hgood.trans (Patterns.zero_one (R : Measure X) hs h₀ h₁)
  · intro Q hQ
    by_contra hnQ
    have h₁ (s : Sample X n) (i : Fin n) (hi : s i ∈ ({y} : Set X))
        (h : ∀ j, j ≠ i → s j = x) : s ∈ (accepted a R Q)ᶜ := by
      change s ∉ accepted a R Q
      rw [once_iff R Q (y := y) hi h, hx, hr, ← hb]
      exact hnQ
    rw [← hx, ← hr] at hbad
    have hl := Patterns.one (R : Measure X) hs h₁
    exact (failure he hQ).not_ge (hbad.le.trans hl)

end
end MinimaxTesting.Theorem4.Pin
