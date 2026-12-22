import Statement.Theorem4.Target
import Statement.Theorem4.Leaves
import Statement.Theorem4.Pin
import Statement.Theorem4.Block
import Statement.Theorem4.Labels
import Statement.Theorem4.Table

/-! Three disjoint blocks and one bulk label enforce an entire auxiliary law. -/
set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting.Theorem4.Force
open Atoms
universe u
variable {X : Type u} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable {n M : ℕ} {a γ w w₁ w₂ w₃ : ℝ}

abbrev Site (ι κ τ : Type) :=
  Unit ⊕ ((Unit ⊕ ι) ⊕ ((Unit ⊕ κ) ⊕ (Unit ⊕ τ)))

private theorem unique_on_sites {I : Type} [Fintype I] (e : I ↪ X)
    (Q Q₀ : ProbabilityMeasure X) (hs : ∑ i, mass Q (e i) = 1)
    (he : ∀ i, mass Q (e i) = mass Q₀ (e i)) : Q = Q₀ := by
  have hs' : ∑ i, mass Q₀ (e i) = 1 := by simpa only [he] using hs
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro x
  have hx : mass Q x = mass Q₀ x := by
    by_cases h : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      exact he i
    · rw [mass_outside_eq_zero e Q hs x h, mass_outside_eq_zero e Q₀ hs' x h]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Q : Measure X) {x}),
    ← ENNReal.ofReal_toReal (measure_ne_top (Q₀ : Measure X) {x})]
  exact congrArg ENNReal.ofReal hx

private theorem block (hn : 2 ≤ n) (ha : 0 < a) (hw : 0 < w)
    (ht : a^n = Real.exp (-((n : ℝ)*γ - Real.log n)))
    {y : ι → ℝ} (hg : Leaves.Good n a w y)
    (f : Unit ⊕ ι → X) (hf : ∀ i, f (.inl ()) ≠ f (.inr i))
    (Q₀ : ProbabilityMeasure X)
    (hq : ∀ i, mass Q₀ (f i) = Sum.elim (fun _ => w*(1-1/(n:ℝ))) y i) :
    ∃ F : ι → ProbabilityMeasure X, (∀ i, 0.992 ≤ original n γ (F i) Q₀) ∧
      ∀ Q : ProbabilityMeasure X, (∀ i, 0.989 < original n γ (F i) Q) →
        w ≤ ∑ i, mass Q (f i) ∧
          (w = ∑ i, mass Q (f i) → ∀ i, mass Q (f i) = mass Q₀ (f i)) := by
  have hp (i : ι) := Pin.leaf hn ha ht Q₀ (f (.inl ())) (f (.inr i)) (hf i)
    (by rw [hq]; exact hg.centre) (by rw [hq]; exact hg.pos i)
    (by rw [hq, hq]; exact hg.interval i)
  let F := fun i => (hp i).choose
  refine ⟨F, fun i => (hp i).choose_spec.1, ?_⟩
  intro Q hQ
  have hprod (i : ι) :
      (w*(1-1/(n:ℝ)))^(n-1) * y i ≤ mass Q (f (.inl ()))^(n-1) * mass Q (f (.inr i)) := by
    have h := (hp i).choose_spec.2 Q (hQ i)
    rw [hq, hq] at h
    exact h
  obtain ⟨hmin, heq⟩ := Block.rigid (Y := fun i => mass Q (f (.inr i)))
    hn hw rfl hg.pos hg.sum (mass_nonneg Q (f (.inl ()))) (fun _ => mass_nonneg _ _) hprod
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  refine ⟨hmin, fun h => ?_⟩
  obtain ⟨hz, hy⟩ := heq h
  rintro (⟨⟩ | i) <;> rw [hq]
  · exact hz.symm
  · exact (congrFun hy i).symm

/-- The prescribed masses determine Q uniquely whenever every forcing label
has original probability above the cutoff. Apply the generic label lemma. -/
theorem row (e : Site ι κ τ ↪ X) (hn : 2 ≤ n) (hγ : 0 < γ) (hM : 2 ≤ M)
    (hcard : 2 + Fintype.card ι + Fintype.card κ + Fintype.card τ ≤ M)
    (ha : 0 < a) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (hs : a + w₁ + w₂ + w₃ = 1)
    (ht : a^n = Real.exp (-((n : ℝ)*γ - Real.log n)))
    {y₁ : ι → ℝ} {y₂ : κ → ℝ} {y₃ : τ → ℝ}
    (hg₁ : Leaves.Good n a w₁ y₁) (hg₂ : Leaves.Good n a w₂ y₂)
    (hg₃ : Leaves.Good n a w₃ y₃)
    (Q₀ : ProbabilityMeasure X)
    (hq : ∀ i, mass Q₀ (e i) = Sum.elim (fun _ => a)
      (Sum.elim (Sum.elim (fun _ => w₁*(1-1/(n:ℝ))) y₁)
        (Sum.elim (Sum.elim (fun _ => w₂*(1-1/(n:ℝ))) y₂)
          (Sum.elim (fun _ => w₃*(1-1/(n:ℝ))) y₃))) i)
    (R : ProbabilityMeasure X) {A : Procedure}
    (hR : 0.992 ≤ original n γ R Q₀)
    (hsmall : (A n γ).eval R Q₀ ≤ 0.989) (hA : Pointwise.{u} A) :
    ∃ E : Experiment X n M, 0.992 ≤ optimise E (original n γ) ∧ report A γ E ≤ 0.989 := by
  let o := e (.inl ())
  let f₁ (i : Unit ⊕ ι) := e (.inr (.inl i))
  let f₂ (i : Unit ⊕ κ) := e (.inr (.inr (.inl i)))
  let f₃ (i : Unit ⊕ τ) := e (.inr (.inr (.inr i)))
  have ho : mass Q₀ o = a := hq (.inl ())
  obtain ⟨B, hB, pin⟩ := Pin.bulk hn ha ht Q₀ o ho
  obtain ⟨F₁, h₁, p₁⟩ := block hn ha hw₁ ht hg₁ f₁
    (by intro i; simp [f₁]) Q₀ (fun i => hq (.inr (.inl i)))
  obtain ⟨F₂, h₂, p₂⟩ := block hn ha hw₂ ht hg₂ f₂
    (by intro i; simp [f₂]) Q₀ (fun i => hq (.inr (.inr (.inl i))))
  obtain ⟨F₃, h₃, p₃⟩ := block hn ha hw₃ ht hg₃ f₃
    (by intro i; simp [f₃]) Q₀ (fun i => hq (.inr (.inr (.inr i))))
  let F : Unit ⊕ (ι ⊕ (κ ⊕ τ)) → ProbabilityMeasure X :=
    Sum.elim (fun _ => B) (Sum.elim F₁ (Sum.elim F₂ F₃))
  refine Labels.row hγ (by omega) hM hA R Q₀ F ?_ hR ?_ hsmall ?_
  · simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  · rintro (⟨⟩ | i | i | i)
    · exact hB
    · exact h₁ i
    · exact h₂ i
    · exact h₃ i
  intro Q hQ
  have h₀ := pin Q (hQ (.inl ()))
  obtain ⟨l₁, eq₁⟩ := p₁ Q (fun i => hQ (.inr (.inl i)))
  obtain ⟨l₂, eq₂⟩ := p₂ Q (fun i => hQ (.inr (.inr (.inl i))))
  obtain ⟨l₃, eq₃⟩ := p₃ Q (fun i => hQ (.inr (.inr (.inr i))))
  have hsplit : (∑ i, mass Q (e i)) =
      mass Q o + ((∑ i, mass Q (f₁ i)) + ((∑ i, mass Q (f₂ i)) + ∑ i, mass Q (f₃ i))) := by
    simp only [Site, Fintype.sum_sum_type, Fintype.sum_unique, o, f₁, f₂, f₃]
  have htop := sum_mass_le e Q
  rw [hsplit] at htop
  have h₁' := eq₁ (by linarith only [l₂, l₃, h₀, htop, hs, l₁])
  have h₂' := eq₂ (by linarith only [l₁, l₃, h₀, htop, hs, l₂])
  have h₃' := eq₃ (by linarith only [l₁, l₂, h₀, htop, hs, l₃])
  refine unique_on_sites e Q Q₀ ?_ ?_
  · rw [hsplit]
    linarith only [l₁, l₂, l₃, h₀, htop, hs]
  · rintro (⟨⟩ | i | i | i)
    · change mass Q o = mass Q₀ o
      linarith only [l₁, l₂, l₃, h₀, htop, hs, ho]
    · exact h₁' i
    · exact h₂' i
    · exact h₃' i

end MinimaxTesting.Theorem4.Force
