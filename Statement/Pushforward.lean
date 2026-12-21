import Statement
import Statement.PushforwardGrid
import Statement.DensityIntegral
import Statement.PrefixProduct

/-! Exact finite path means for arbitrary functions of the rounded likelihood vector. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.Prefix
noncomputable section
universe u

variable {X : Type u} [MeasurableSpace X] {C n M d : ℕ}

section FiniteMap
variable (μ : Measure X) [IsProbabilityMeasure μ] {g : X → Fin C} (hg : Measurable g)

/-- The masses of the finite alphabet under a measurable one-observation map. -/
def indexedLaw : Weights C where
  val i := (μ.map g).real {i}
  nonnegative _ := measureReal_nonneg
  sum_one := by
    rw [sum_measureReal_singleton, Finset.coe_univ, map_measureReal_apply hg .univ,
      Set.preimage_univ, probReal_univ]

theorem cdf_indexedLaw (k : ℕ) :
    cdf (indexedLaw μ hg) k = μ.real {x | (g x).val < k} := by
  unfold cdf indexedLaw
  dsimp only
  rw [← Finset.sum_filter, sum_measureReal_singleton, map_measureReal_apply hg
    (Finset.measurableSet _)]
  congr 1
  ext x
  simp

/-- A score on a finite path is automatically measurable and integrable. -/
theorem pathMean_indexedLaw (n : ℕ) (F : (Fin n → Fin C) → ℝ) :
    pathMean (indexedLaw μ hg) n F =
      ∫ x, F (fun j => g (x j)) ∂Measure.pi (fun _ : Fin n => μ) := by
  calc
    _ = ∫ y, F y ∂Measure.pi (fun _ : Fin n => μ.map g) := by
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
      rfl
    _ = _ := by
      have h : Measurable (fun x : Sample X n => fun j => g (x j)) :=
        Measurable.of_eval fun j => hg.comp (measurable_pi_apply j)
      rw [← Measure.pi_map_pi (μ := fun _ : Fin n => μ) (f := fun _ => g)
        (fun _ => hg.aemeasurable)]
      exact integral_map_of_stronglyMeasurable h (measurable_of_finite F).stronglyMeasurable

end FiniteMap

variable (E : Experiment X n M)

section Exact
variable (β : ℝ) (e : Code M d)

/-- Index a single observation by all of its rounded likelihood coordinates. -/
def encode (z : X) : Fin ((d+2)^M) :=
  e.symm fun i => digit β d M (E.letterDensity E.meanLaw i z)

theorem encode_measurable : Measurable (encode E β e) :=
  (measurable_of_finite e.symm).comp <| Measurable.of_eval fun i =>
    (digit_measurable β d M).comp (E.measurable_letterDensity E.meanLaw i)

theorem decode_encode (z : X) (i : Fin M) :
    decode β e (encode E β e z) i = Power.grid β d M (E.letterDensity E.meanLaw i z) := by
  rw [decode, encode, Equiv.apply_symm_apply, level_digit]

def bins : Weights ((d+2)^M) :=
  indexedLaw (E.meanLaw : Measure X) (encode_measurable E β e)

theorem cdf_bins (k : ℕ) :
    cdf (bins E β e) k = (E.meanLaw : Measure X).real {z | (encode E β e z).val < k} :=
  cdf_indexedLaw _ (encode_measurable E β e) k

/-- Only the score on the finite set of possible product vectors affects the integral. -/
theorem pathMean_rounded (f : (Fin M → ℝ) → ℝ) :
    pathMean (bins E β e) n (fun x => f (fun i => ∏ j, decode β e (x j) i)) =
      ∫ x, f (E.rounded β d x) ∂Measure.pi (fun _ : Fin n => (E.meanLaw : Measure X)) := by
  rw [bins, pathMean_indexedLaw]
  simp only [decode_encode]
  rfl

end Exact

theorem vector_bounds {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (e : Code M d)
    (x : Fin n → Fin ((d+2)^M)) (i : Fin M) :
    (∏ j, decode β e (x j) i) ∈ Set.Icc (0:ℝ) ((M:ℝ)^n) := by
  have h (j) := decode_bounds hβ e (x j) i
  refine ⟨Finset.prod_nonneg (fun j _ => (h j).1), ?_⟩
  have hu := Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => (h j).1) (fun j _ => (h j).2)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hu

/-- T13 applies to the true rounded integral with no loss beyond the prefix error. -/
theorem prefix_rounded_error {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (e : Code M d)
    {δ : ℝ} (hd : 0 ≤ δ) {a : ℕ → ℝ} (ha : close (bins E β e) δ a)
    {B : ℝ} (hB : 0 ≤ B) (f : (Fin M → ℝ) → ℝ)
    (hf : ∀ v : Fin M → ℝ, (∀ i, v i ∈ Set.Icc (0:ℝ) ((M:ℝ)^n)) → |f v| ≤ B) :
    |pathMean (law (bins E β e) hd ha) n (fun x => f (fun i => ∏ j, decode β e (x j) i)) -
      ∫ x, f (E.rounded β d x) ∂Measure.pi (fun _ : Fin n => (E.meanLaw : Measure X))| ≤
      n * (6 * ((d+2)^M : ℕ) * δ * B) := by
  rw [← pathMean_rounded E β e f]
  exact prefix_error _ hd ha hB n _ fun x => hf _ (vector_bounds hβ e x)

/-- Joint finite realization, one-observation queries, and error from approximate queries. -/
theorem pushforward (β : ℝ) (d : ℕ) :
    Nonempty (Code M d) ∧ ∀ e : Code M d,
    Measurable (encode E β e) ∧
    (∀ z i, decode β e (encode E β e z) i =
      Power.grid β d M (E.letterDensity E.meanLaw i z)) ∧
    (∀ k, cdf (bins E β e) k = (E.meanLaw : Measure X).real {z | (encode E β e z).val < k}) ∧
    (∀ f : (Fin M → ℝ) → ℝ,
      pathMean (bins E β e) n (fun x => f (fun i => ∏ j, decode β e (x j) i)) =
        ∫ x, f (E.rounded β d x) ∂Measure.pi (fun _ : Fin n => (E.meanLaw : Measure X))) ∧
    (β ∈ Set.Icc (0:ℝ) 1 →
      (∀ x i, decode β e x i ∈ Set.Icc (0:ℝ) M) ∧
      (∀ (x : Fin n → Fin ((d+2)^M)) i,
        (∏ j, decode β e (x j) i) ∈ Set.Icc (0:ℝ) ((M:ℝ)^n)) ∧
      ∀ {δ : ℝ} (hd : 0 ≤ δ) {a : ℕ → ℝ} (ha : close (bins E β e) δ a)
        {B : ℝ}, 0 ≤ B → ∀ f : (Fin M → ℝ) → ℝ,
        (∀ v : Fin M → ℝ, (∀ i, v i ∈ Set.Icc (0:ℝ) ((M:ℝ)^n)) → |f v| ≤ B) →
        |pathMean (law (bins E β e) hd ha) n (fun x => f (fun i => ∏ j, decode β e (x j) i)) -
          ∫ x, f (E.rounded β d x) ∂Measure.pi (fun _ : Fin n => (E.meanLaw : Measure X))| ≤
          n * (6 * ((d+2)^M : ℕ) * δ * B)) := by
  exact ⟨⟨radix M d⟩, fun e =>
    ⟨encode_measurable E β e, decode_encode E β e, cdf_bins E β e, pathMean_rounded E β e,
      fun hβ => ⟨decode_bounds hβ e, vector_bounds hβ e, prefix_rounded_error E hβ e⟩⟩⟩

end
end MinimaxTesting.Prefix
