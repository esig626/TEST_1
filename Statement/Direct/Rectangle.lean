import Statement
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Finite character extraction in V5. Only the specification expands over words.
The transform uses the individual offsets, a scalar power, and one sum per axis. -/
set_option autoImplicit false
open scoped Classical
open Finset

namespace MinimaxTesting.Direct.Rectangle
noncomputable section

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
variable {F : ι → Type} [∀ i, AddCommGroup (F i)] [∀ i, Fintype (F i)]
variable (box : ∀ i, Finset (F i)) (code : A → ∀ i, F i) (a : A → ℝ) (n : ℕ)

def coefficient (ψ : AddChar (∀ i, F i) ℂ) : ℂ :=
  ∏ i, ∑ z ∈ box i, ψ (-(Pi.single i z))

def signal (ψ : AddChar (∀ i, F i) ℂ) : ℂ :=
  ∑ j, (a j : ℂ) * ψ (code j)

def value : ℝ :=
  ((Fintype.card (∀ i, F i) : ℂ)⁻¹ *
    ∑ ψ : AddChar (∀ i, F i) ℂ, (signal code a ψ)^n * coefficient box ψ).re

def hits (w : Fin n → A) : Prop :=
  (∑ t, code (w t)) ∈ Fintype.piFinset box

private theorem phase {G : Type} [AddCommGroup G] {I : Type} (s : Finset I)
    (ψ : AddChar G ℂ) (z : I → G) :
    ∏ i ∈ s, ψ (z i) = ψ (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, ψ.map_add_eq_mul]

omit [∀ i, Fintype (F i)] in
private theorem coeff_eq (ψ : AddChar (∀ i, F i) ℂ) :
    coefficient box ψ = ∑ z ∈ Fintype.piFinset box, ψ (-z) := by
  unfold coefficient
  rw [prod_univ_sum box (fun i z => ψ (-(Pi.single i z)))]
  refine sum_congr rfl fun z _ => ?_
  rw [phase, sum_neg_distrib]
  congr 2
  ext j
  simp

private theorem isolate (y : ∀ i, F i) :
    (Fintype.card (∀ i, F i) : ℂ)⁻¹ *
      (∑ ψ : AddChar (∀ i, F i) ℂ, ψ y * coefficient box ψ) =
        if y ∈ Fintype.piFinset box then (1 : ℂ) else 0 := by
  have fac (ψ : AddChar (∀ i, F i) ℂ) : ψ y * coefficient box ψ =
      ∑ z ∈ Fintype.piFinset box, ψ (y - z) := by
    simp only [coeff_eq, mul_sum, sub_eq_add_neg, AddChar.map_add_eq_mul]
  simp_rw [fac]
  rw [sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
  have hc : (Fintype.card (∀ i, F i) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sum_ite_eq, mul_ite, inv_mul_cancel₀ hc, mul_zero]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (F i)] in
private theorem expand (ψ : AddChar (∀ i, F i) ℂ) :
    signal code a ψ ^ n =
      ∑ w : Fin n → A, ((∏ t, a (w t) : ℝ) : ℂ) * ψ (∑ t, code (w t)) := by
  unfold signal
  rw [sum_pow']
  simp only [Fintype.piFinset_univ, prod_mul_distrib, phase, Complex.ofReal_prod]

theorem extract :
    value box code a n = ∑ w : Fin n → A, if hits box code n w then ∏ t, a (w t) else 0 := by
  unfold value
  simp_rw [expand, sum_mul, mul_assoc]
  rw [sum_comm, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum, mul_left_comm, isolate]
  unfold hits
  split <;> simp only [mul_one, mul_zero, Complex.ofReal_re, Complex.zero_re]

/-- Exact extraction, detection of a unit witness and validity of a positive
report. The approximation premise is local to this finite scalar. -/
theorem decision (ha : ∀ j, 0 ≤ a j) :
    value box code a n = (∑ w : Fin n → A,
      if hits box code n w then ∏ t, a (w t) else 0) ∧
    ∀ z : ℝ, |z - value box code a n| ≤ 1/8 →
      ((∃ w : Fin n → A, hits box code n w ∧ ∀ t, a (w t) = 1) → 1/4 < z) ∧
      (1/4 < z → ∃ w : Fin n → A, hits box code n w ∧ ∀ t, 0 < a (w t)) := by
  refine ⟨extract box code a n, fun z hz => ?_⟩
  rw [extract] at hz
  let f (w : Fin n → A) := if hits box code n w then ∏ t, a (w t) else 0
  change |z - ∑ w, f w| ≤ 1/8 at hz
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  have hn (w : Fin n → A) : 0 ≤ f w := by
    unfold f
    split
    · exact prod_nonneg fun _ _ => ha _
    · exact le_rfl
  constructor
  · rintro ⟨w, hw, hw'⟩
    have hs : f w ≤ ∑ v, f v := single_le_sum (fun j _ => hn j) (mem_univ w)
    have he : f w = 1 := by simp [f, hw, hw']
    linarith
  · intro h
    have hs : 0 < ∑ w, f w := by linarith
    have hex : ∃ w, 0 < f w := by
      by_contra! he
      exact hs.not_ge (sum_nonpos fun w _ => he w)
    obtain ⟨w, hw⟩ := hex
    unfold f at hw
    split at hw
    · next hh =>
        refine ⟨w, hh, fun t => (ha _).lt_of_ne ?_⟩
        intro ht
        exact hw.ne' (prod_eq_zero (mem_univ t) ht.symm)
    · exact (lt_irrefl _ hw).elim

end
end MinimaxTesting.Direct.Rectangle
