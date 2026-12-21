import Statement
import Statement.MaskSeries

/-! Joint replay target for I11. -/
set_option autoImplicit false
open MeasureTheory Finset
open scoped Classical

namespace MinimaxTesting.Mask
noncomputable section
universe u

/-- Uniform optimality, legal scalar observations, the exact series, and the word encoding.
Order zero is the original unrestricted minimax risk, and p ≥ 1 is the optimized power score. -/
theorem realization :
    (∀ {X : Type u} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
      {n M : ℕ} [NeZero M] (E : Experiment X n M) {p : ℝ}, (p = 0 ∨ 1 ≤ p) →
      ∀ T : Fin M → Equiv.Perm X,
      (∀ a i x, (E.R (i+a) : Measure X).real {T a x} = (E.R i : Measure X).real {x}) →
      score E p = 1 - objective p (mass E) (flat M)) ∧
    (∀ {W : Type u} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
      {n M q : ℕ} [NeZero M] (D : Design W M q) (P : Law W) (hn : 0 < n),
      let E := row D P hn
      (∀ f : Query W M,
        (∫ z, f z (fun i => E.letterDensity E.meanLaw i z) ∂(E.meanLaw : Measure (Obs W M))) =
          (1-D.rate) * f (.inl ()) (fun _ => 1) + ∑ x, P.val x * coeff D f x) ∧
      (∀ i j, 1 - D.rate ≤ E.letterOverlap E.meanLaw i j) ∧
      (1-D.rate)^n * (1 - (M : ℝ)⁻¹) ≤ E.minimaxRisk ∧
      (∀ p : ℝ, (p = 0 ∨ 1 ≤ p) →
        score E p = 1 - objective p (mass E) (flat M) ∧
        score E p = (M : ℝ)⁻¹ * countSum p (factor D P) (mask D) univ n ∧
        moment D P p 1 = gap p q ∧
        (Separated D → score E p =
          (1-D.rate)^n * (gap p M / M) +
          ∑ k ∈ range n, bin (1-D.rate) (D.rate/q) n (k+1) * moment D P p (k+1)))) ∧
    (∀ {F : Type u} [Fintype F] [Nonempty F] {M : ℕ} [NeZero M]
      (hM : 4 * Fintype.card F ^ 6 ≤ M) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1),
      let D := words hM hρ
      Separated D ∧
      (∀ x y, (D.sets x ∩ D.sets y).card = (univ.filter fun i => x i = y i).card) ∧
      (∀ (P : Law (F → F)) (p : ℝ), moment D P p 2 =
        ∑ x, ∑ y, P.val x * P.val y * gap p (univ.filter fun i => x i = y i).card)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ _ n M _ E p hp T hT
    exact score_eq E hp T hT
  · intro W _ _ _ n M q _ D P hn
    exact ⟨row_query D P hn, row_overlap D P hn, risk_floor D P hn, fun p hp =>
      ⟨row_score D P hn hp, row_count D P hn hp, moment_one D P p,
        fun hD => score_series D P hD hn hp⟩⟩
  · intro F _ _ M _ hM ρ hρ
    exact ⟨words_separated hM hρ, words_pair hM hρ, moment_pair hM hρ⟩

end
end MinimaxTesting.Mask
