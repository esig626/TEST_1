module

public import Statement.Exact
public import Statement.Expansion

/-!
# Product and mixture densities under the frozen hypotheses

Compare the two measures on measurable rectangles, using the finite
product integral identity with each coordinate measure restricted to
the corresponding side of the rectangle. The same label occurs at
every coordinate of each term of the mixture.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped BigOperators Classical ENNReal

namespace MinimaxTesting.Exact.Products

noncomputable section

universe u

variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

/-- Density of a single product law. -/
def p (r : Fin M → X → ℝ) (j : Fin M) (x : Sample X n) : ℝ :=
  ∏ i, r j (x i)

/-- Density of the mixture of product laws. -/
def q (r : Fin M → X → ℝ) (w : Weights M) (x : Sample X n) : ℝ :=
  ∑ j, w.val j * p r j x

theorem sample_probability (E : Experiment X n M) (j : Fin M) :
    IsProbabilityMeasure (E.sampleLaw j) := by
  unfold Experiment.sampleLaw
  infer_instance

theorem mixture_probability (E : Experiment X n M) (w : Weights M) :
    IsProbabilityMeasure (E.mixture w) := by
  have : ∀ j, IsProbabilityMeasure (E.sampleLaw j) := sample_probability E
  constructor
  unfold Experiment.mixture
  rw [sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => w.nonnegative i), w.sum_one,
    ENNReal.ofReal_one]

variable {E : Experiment X n M} {μ : Measure X} {r : Fin M → X → ℝ}
  (hr : Densities E μ r)

include hr

theorem p_nonneg (j : Fin M) (x : Sample X n) : 0 ≤ p r j x :=
  Finset.prod_nonneg fun _ _ => (hr j).2.1 _

theorem q_nonneg (w : Weights M) (x : Sample X n) : 0 ≤ q r w x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (w.nonnegative j) (p_nonneg hr j x)

theorem p_measurable (j : Fin M) : Measurable (p (n := n) r j) :=
  Finset.measurable_prod _ fun i _ => (hr j).1.comp (measurable_pi_apply i)

theorem q_measurable (w : Weights M) : Measurable (q (n := n) r w) :=
  Finset.measurable_sum _ fun j _ => measurable_const.mul (p_measurable hr j)

theorem p_density [SigmaFinite μ] (j : Fin M) :
    (Measure.pi (fun _ : Fin n => μ)).withDensity
      (fun x => ENNReal.ofReal (p r j x)) = E.sampleLaw j := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hi : ∀ i, Integrable (r j) (μ.restrict (s i)) :=
    fun _ => (Expan.density_integrable hr j).restrict
  have hp : Integrable (p (n := n) r j) (Measure.pi (fun i => μ.restrict (s i))) :=
    Integrable.fintype_prod (f := fun _ => r j) hi
  rw [← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ (p_nonneg hr j))]
  unfold p
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => r j),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hr j).2.1)]
  apply Finset.prod_congr rfl
  intro i _
  rw [ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (hr j).2.1),
    ← withDensity_apply _ (hs i), (hr j).2.2]

theorem q_density [SigmaFinite μ] (w : Weights M) :
    (Measure.pi (fun _ : Fin n => μ)).withDensity
      (fun x => ENNReal.ofReal (q r w x)) = E.mixture w := by
  have he (x : Sample X n) :
      ENNReal.ofReal (q r w x) =
        ∑ j, ENNReal.ofReal (w.val j) * ENNReal.ofReal (p r j x) := by
    unfold q
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (w.nonnegative j) (p_nonneg hr j x))]
    exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (w.nonnegative j)
  ext s hs
  rw [withDensity_apply _ hs, Experiment.mixture, sum_apply]
  simp_rw [he]
  rw [lintegral_finsetSum _
    (f := fun j (x : Sample X n) => ENNReal.ofReal (w.val j) * ENNReal.ofReal (p r j x))
    (fun j _ => measurable_const.mul (p_measurable hr j).ennreal_ofReal)]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_const_mul _ (p_measurable hr j).ennreal_ofReal,
    ← withDensity_apply _ hs, p_density hr j, smul_apply, smul_eq_mul]

end

end MinimaxTesting.Exact.Products

end
