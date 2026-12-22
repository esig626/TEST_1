import Statement.Theorem4.Target
import Statement.Theorem4.Atoms
import Statement.Theorem4.Patterns
import Statement.Theorem4.Signs
import Statement.Theorem4.Margins

/-! Probability separation at the frozen closed threshold for discrete witness laws. -/
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting.Theorem4.Tails
open Atoms

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
variable {n : ℕ} {γ a β b t u : ℝ} {o x y : X}

/-- Omit zero-mass sites from the allowable single exceptions. -/
private theorem exceptions (R : ProbabilityMeasure X) (o : X) :
    (R : Measure X).real {i | i ≠ o ∧ 0 < mass R i} = 1 - mass R o := by
  have he : {i | i ≠ o ∧ 0 < mass R i} =ᵐ[(R : Measure X)] ({o} : Set X)ᶜ := by
    have hr : ∀ᵐ i ∂(R : Measure X), 0 < mass R i :=
      ae_iff_of_countable.mpr fun i hi => ENNReal.toReal_pos hi (measure_ne_top _ _)
    filter_upwards [hr] with i hi
    simp [hi]
  rw [measureReal_congr he, probReal_compl_eq_one_sub (measurableSet_singleton o)]
  rfl

private theorem pair_bound {p q : ℝ} (hp : 0.999 / (10 * (n : ℝ)) ≤ p)
    (hq : 0.999 / (10 * (n : ℝ)) ≤ q) (hβ : 0 < β) :
    n.choose 2 * 3 * (0.999 / (10 * (n : ℝ))) ^ 2 * β ^ (n - 2) ≤
      n.choose 2 * (p ^ 2 + 2 * p * q) * β ^ (n - 2) := by
  have h₀ : 0 ≤ 0.999 / (10 * (n : ℝ)) := by positivity
  have hp2 := pow_le_pow_left₀ h₀ hp 2
  have hpq := mul_le_mul hp hq h₀ (h₀.trans hp)
  rw [mul_assoc (↑(n.choose 2) : ℝ) 3]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [hp2, hpq]) (Nat.cast_nonneg _))
    (by positivity)

/-- The positive-positive pair succeeds and the mixed pair passes at equality. -/
theorem high (hn : 100 ≤ n) (ha : 0 < a)
    (he : a ^ n = Real.exp (-(n * γ - Real.log n)))
    (hβ : β = 1 - 1 / (5 * n : ℝ)) (hb : 0 < b) (hb2 : b ^ 2 = β ^ (n - 2))
    (R Q : ProbabilityMeasure X) (hxo : x ≠ o) (hyo : y ≠ o) (hxy : x ≠ y)
    (hRo : mass R o = β) (hQo : mass Q o = a)
    (hRx : 0.999 / (10 * (n : ℝ)) ≤ mass R x) (hRy : 0.999 / (10 * (n : ℝ)) ≤ mass R y)
    (ht : 0 < t) (hQx : mass Q x / mass R x = a * b * Real.exp t)
    (hQy : mass Q y / mass R y = a * b * Real.exp (-t))
    (hrest : ∀ i, i ≠ o → 0 < mass R i →
      ∃ r : ℝ, -0.01 ≤ r ∧ mass Q i / mass R i = a * b * Real.exp r) :
    0.992 ≤ original n γ R Q := by
  obtain ⟨hβ₀, _, hzero, hone, heq, _, _, hpp⟩ :=
    Signs.comparisons (by omega : 2 ≤ n) ha hβ hb hb2
  let f (i : X) := mass Q i / mass R i
  let S := {i : X | i ≠ o ∧ 0 < mass R i}
  let A := {z : Sample X n | a ^ n ≤ ∏ i, f (z i)}
  have hf : f o = a / β := by simp [f, hQo, hRo]
  have hfx : f x = _ := hQx
  have hfy : f y = _ := hQy
  have hS : o ∉ S := by simp [S]
  have h₀ : (fun _ => o) ∈ A := by
    change a ^ n ≤ ∏ _i : Fin n, f o
    simpa only [hf, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hzero
  have h₁ (z : Sample X n) (i : Fin n) (hi : z i ∈ S) (hz : ∀ j, j ≠ i → z j = o) :
      z ∈ A := by
    obtain ⟨r, hr, hr'⟩ := hrest (z i) hi.1 hi.2
    change a ^ n ≤ ∏ k, f (z k)
    rw [Patterns.prod_one f hz, hf, show f (z i) = _ from hr']
    exact hone r hr
  have h₂ (z : Sample X n) (i j : Fin n) (hij : i ≠ j)
      (hi : z i = x) (hj : z j ∈ ({x,y} : Set X)) (hz : ∀ k, k ≠ i → k ≠ j → z k = o) :
      z ∈ A := by
    change a ^ n ≤ ∏ k, f (z k)
    rw [Patterns.prod_two f hij hz, hi, hf, hfx]
    rcases (show z j = x ∨ z j = y from hj) with hj | hj
    · rw [hj, hfx]
      exact (hpp t t ht ht).le
    · rw [hj, hfy]
      exact (heq t).ge
  have hm := Patterns.all (R : Measure X) hS hxo hyo hxy h₀ h₁ h₂
  have hs : (R : Measure X).real S = 1 - β := (exceptions R o).trans (by rw [hRo])
  rw [hs, show (R : Measure X).real {o} = β from hRo] at hm
  rw [original_ratios, ← he]
  exact (Margins.separation hn hβ).1.le.trans
    ((add_le_add_right (pair_bound hRx hRy hβ₀) _).trans hm)

/-- In the separated pair the negative-negative and mixed patterns all fail. -/
theorem low (hn : 100 ≤ n) (ha : 0 < a)
    (he : a ^ n = Real.exp (-(n * γ - Real.log n)))
    (hβ : β = 1 - 1 / (5 * n : ℝ)) (hb : 0 < b) (hb2 : b ^ 2 = β ^ (n - 2))
    (R Q : ProbabilityMeasure X) (hxo : x ≠ o) (hyo : y ≠ o) (hxy : x ≠ y)
    (hRo : mass R o = β) (hQo : mass Q o = a)
    (hRx : 0.999 / (10 * (n : ℝ)) ≤ mass R x) (hRy : 0.999 / (10 * (n : ℝ)) ≤ mass R y)
    (ht : 0 < t) (htu : t < u) (hQx : mass Q x / mass R x = a * b * Real.exp t)
    (hQy : mass Q y / mass R y = a * b * Real.exp (-u)) :
    original n γ R Q ≤ 0.989 := by
  obtain ⟨hβ₀, _, _, _, _, hmix, hmm, _⟩ :=
    Signs.comparisons (by omega : 2 ≤ n) ha hβ hb hb2
  let f (i : X) := mass Q i / mass R i
  let A := {z : Sample X n | a ^ n ≤ ∏ i, f (z i)}
  have hf : f o = a / β := by simp [f, hQo, hRo]
  have hfx : f x = _ := hQx
  have hfy : f y = _ := hQy
  have hu := ht.trans htu
  have h₂ (z : Sample X n) (i j : Fin n) (hij : i ≠ j)
      (hi : z i = y) (hj : z j ∈ ({y,x} : Set X)) (hz : ∀ k, k ≠ i → k ≠ j → z k = o) :
      z ∈ Aᶜ := by
    change ¬ a ^ n ≤ ∏ k, f (z k)
    rw [Patterns.prod_two f hij hz, hi, hf, hfy]
    rcases (show z j = y ∨ z j = x from hj) with hj | hj
    · rw [hj, hfy]
      exact (hmm u u hu hu).not_ge
    · rw [hj, hfx, mul_right_comm]
      exact (hmix t u htu).not_ge
  have hm := Patterns.two (R : Measure X) hyo hxo hxy.symm h₂
  rw [show (R : Measure X).real {o} = β from hRo,
    probReal_compl_eq_one_sub (Set.to_countable A).measurableSet] at hm
  have hsmall := ((Margins.separation hn hβ).2.trans_le
    (pair_bound hRy hRx hβ₀)).trans_le hm
  rw [original_ratios, ← he]
  change (Measure.pi (fun _ : Fin n => (R : Measure X))).real A ≤ 0.989
  linarith only [hsmall]

end MinimaxTesting.Theorem4.Tails
