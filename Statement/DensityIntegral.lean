import Statement
import Statement.DensityGrid

/-! Mean-law control of the score and mass errors introduced by a scalar grid. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {M n : ℕ}

namespace Power

theorem pair_integrable {μ : Measure X} {z : X → Fin M → ℝ}
    (hi : ∀ i, Integrable (fun x => z x i) μ) :
    Integrable (fun x => pairMass (z x)) μ := by
  exact (integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum (Finset.univ.erase i) fun j _ => (hi i).inf (hi j))).div_const _

theorem deficit_integrable (hne : (Finset.univ : Finset (Fin M)).Nonempty)
    {μ : Measure X} {z : X → Fin M → ℝ}
    (hm : ∀ i, Measurable (fun x => z x i)) (hi : ∀ i, Integrable (fun x => z x i) μ)
    (hz : ∀ x i, 0 ≤ z x i) (w : Weights M) :
    Integrable (fun x => deficit w (z x)) μ := by
  have h : Measurable (fun x => deficit w (z x)) :=
    (Finset.measurable_sum _ fun i _ => measurable_const.mul (hm i)).sub
      ((Finset.measurable_sum _ fun i _ =>
        (measurable_const.mul (hm i)).pow_const ((M : ℝ)+2)).pow_const _)
  exact (pair_integrable hi).mono_nonneg h.aestronglyMeasurable
    (.of_forall fun x => (deficit_bounds w (hz x) hne).1)
    (.of_forall fun x => (deficit_bounds w (hz x) hne).2)

theorem compare_integrals {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (a b : ℝ)
    (h : ∀ᵐ x ∂μ, g x ≤ f x ∧ a * f x ≤ g x + b) :
    (∫ x, g x ∂μ) ≤ (∫ x, f x ∂μ) ∧ a * (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + b := by
  refine ⟨integral_mono_ae hg hf (h.mono fun _ hx => hx.1), ?_⟩
  have hr := integral_mono_ae (hf.const_mul a) (hg.add (integrable_const b))
    (h.mono fun _ hx => hx.2)
  change (∫ x, a * f x ∂μ) ≤ ∫ x, g x + b ∂μ at hr
  simpa only [integral_const_mul, integral_add hg (integrable_const b),
    integral_const, probReal_univ, one_smul] using hr

end Power
namespace Experiment
variable (E : Experiment X n M)

def rounded (β : ℝ) (d : ℕ) (x : Sample X n) (i : Fin M) :=
  ∏ j, Power.grid β d M (E.letterDensity E.meanLaw i (x j))

theorem rounded_integrals {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) (w : Weights M) :
    let μ := E.meanLaw
    let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
    let A := E.totalOverlap μ
    let Y := ∫ x, Power.pairMass (E.rounded β d x) ∂P
    let F := 1 - E.powerIntegral μ ((M:ℝ)+2) w
    let Z := ∫ x, Power.deficit w (E.rounded β d x) ∂P
    let δ := β^d * (M : ℝ)^n
    (Y ≤ A ∧ β^n * A ≤ Y + (M:ℝ)^2 * δ) ∧ (Z ≤ F ∧ β^n * F ≤ Z + δ) := by
  let μ := E.meanLaw
  let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
  let z := E.likelihoodVector μ
  let y := E.rounded β d
  let δ := β^d * (M : ℝ)^n
  have hn := E.labelsNonempty
  have hp := hβ.1
  have hc := pow_nonneg hp n
  have hd : 0 ≤ δ := by unfold δ; positivity
  have h0 (x i) : 0 ≤ z x i := E.productDensity_nonneg μ i x
  have hj (i) : Integrable (fun x => z x i) P := E.integrable_productDensity μ i
  have hm (i) : Measurable (fun x => z x i) := E.measurable_productDensity μ i
  have hy (i) : Measurable (fun x => y x i) :=
    Finset.measurable_prod _ fun j _ => (Power.grid_measurable β d M).comp
      ((E.measurable_letterDensity μ i).comp (measurable_pi_apply j))
  have hpos (x i) : 0 ≤ y x i := by
    refine Finset.prod_nonneg fun j _ => ?_
    rcases Power.grid_finite β d M (E.letterDensity μ i (x j)) with he | ⟨k,_,he⟩
    · exact he.ge
    · rw [he]; positivity
  have ha : ∀ᵐ x ∂P, ∀ j i, E.letterDensity μ i (x j) ≤ (M : ℝ) :=
    ae_all_iff.mpr fun j =>
      (measurePreserving_eval (fun _ : Fin n => (μ : Measure X)) j).quasiMeasurePreserving.ae
        E.meanLaw_spec.2
  have hh : ∀ᵐ x ∂P, ∀ i, y x i ≤ z x i ∧ β^n * z x i ≤ y x i + δ := by
    filter_upwards [ha] with x hx i
    have h := Power.grid_products hβ d (Nat.cast_nonneg M)
      (fun j => E.letterDensity μ i (x j)) (fun j => ⟨ENNReal.toReal_nonneg, hx j i⟩)
    exact ⟨h.1.2,h.2⟩
  have hi (i) : Integrable (fun x => y x i) P :=
    (hj i).mono_nonneg (hy i).aestronglyMeasurable (.of_forall fun x => hpos x i)
      (hh.mono fun _ hx => (hx i).1)
  have he : (∫ x, Power.deficit w (z x) ∂P) =
      1 - E.powerIntegral μ ((M:ℝ)+2) w := by
    rw [← E.proposal_score μ E.meanLaw_spec.1]
    exact integral_congr_ae (.of_forall fun x => (Power.normalize w (h0 x) hn).2.symm)
  dsimp only
  rw [← E.proposal_mass, ← he]
  constructor
  · apply Power.compare_integrals (Power.pair_integrable hj) (Power.pair_integrable hi)
    filter_upwards [hh] with x hx
    refine ⟨?_, Power.pair_comparison hc hd (fun i => (hx i).2)⟩
    simpa using Power.pair_comparison (x := y x) (y := z x) zero_le_one
      (le_refl (0:ℝ)) (by simpa using (fun i => (hx i).1))
  · apply Power.compare_integrals (Power.deficit_integrable hn hm hj h0 w)
      (Power.deficit_integrable hn hy hi hpos w)
    filter_upwards [hh] with x hx
    refine ⟨?_, Power.deficit_comparison hn w (h0 x) (hpos x) hc hd (fun i => (hx i).2)⟩
    simpa using Power.deficit_comparison hn w (hpos x) (h0 x) zero_le_one
      (le_refl (0:ℝ)) (by simpa using (fun i => (hx i).1))

end Experiment
end
end MinimaxTesting
