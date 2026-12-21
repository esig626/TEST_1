import Statement
import Statement.Certificate
import Statement.WeightGridRelative

/-! Analysis of a bounded score for the pairwise proposal. -/
set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

namespace Power

def pairMass (z : Fin M → ℝ) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, min (z i) (z j)) / 2

def deficit (w : Weights M) (z : Fin M → ℝ) : ℝ :=
  (∑ i, w.val i * z i) - norm ((M : ℝ) + 2) (fun i => w.val i * z i)

def normalized (w : Weights M) (z : Fin M → ℝ) : ℝ := deficit w z / pairMass z

theorem row_le_mass {z : Fin M → ℝ} (hz : ∀ i, 0 ≤ z i) (i : Fin M) :
    (∑ j ∈ Finset.univ.erase i, min (z i) (z j)) ≤ pairMass z := by
  let row (l : Fin M) := ∑ j ∈ Finset.univ.erase l, min (z l) (z j)
  have hr : row i ≤ ∑ j ∈ Finset.univ.erase i, row j := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [min_comm]
    exact Finset.single_le_sum (f := fun l => min (z j) (z l))
      (fun l _ => le_min (hz j) (hz l))
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm,Finset.mem_univ _⟩)
  change row i ≤ (∑ j, row j) / 2
  rw [← Finset.sum_erase_add _ row (Finset.mem_univ i)]
  linarith

theorem deficit_bounds (w : Weights M) {z : Fin M → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hne : (Finset.univ : Finset (Fin M)).Nonempty) :
    0 ≤ deficit w z ∧ deficit w z ≤ pairMass z := by
  let v (i : Fin M) := w.val i * z i
  let p := (M : ℝ) + 2
  have hp : 1 ≤ p := by unfold p; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hv (i : Fin M) : 0 ≤ v i := mul_nonneg (w.nonnegative i) (hz i)
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image Finset.univ z hne
  have hle := (Finset.le_sup' v hi).trans (interpolation hne hp hv).1
  refine ⟨sub_nonneg.mpr (norm_le_sum hne hp hv), ?_⟩
  change (∑ j, v j) - norm p v ≤ _
  rw [← Finset.sum_erase_add _ v hi]
  have hsum : ∑ j ∈ Finset.univ.erase i, v j ≤ pairMass z := by
    refine le_trans (Finset.sum_le_sum ?_) (row_le_mass hz i)
    intro j _
    rw [min_eq_right (hm j (Finset.mem_univ j))]
    exact mul_le_of_le_one_left (hz j) ((Finset.single_le_sum (f := w.val)
      (fun l _ => w.nonnegative l) (Finset.mem_univ j)).trans_eq w.sum_one)
  linarith

theorem normalize (w : Weights M) {z : Fin M → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hne : (Finset.univ : Finset (Fin M)).Nonempty) :
    normalized w z ∈ Set.Icc (0 : ℝ) 1 ∧ pairMass z * normalized w z = deficit w z := by
  obtain ⟨hg,hl⟩ := deficit_bounds w hz hne
  rcases (hg.trans hl).eq_or_lt with he|hp
  · have h0 := le_antisymm (hl.trans he.ge) hg
    simp [normalized, ← he, h0]
  · exact ⟨⟨div_nonneg hg hp.le, (div_le_one hp).mpr hl⟩, mul_div_cancel₀ _ hp.ne'⟩

end Power

namespace Experiment
variable (E : Experiment X n M) (μ : ProbabilityMeasure X)

def likelihoodVector (x : Sample X n) (i : Fin M) : ℝ := E.productDensity μ i x

theorem proposal_mass :
    (∫ x, Power.pairMass (E.likelihoodVector μ x)
      ∂(Measure.pi (fun _ : Fin n => (μ : Measure X)))) = E.totalOverlap μ := by
  let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
  have h (i j : Fin M) : Integrable (fun x =>
      min (E.productDensity μ i x) (E.productDensity μ j x)) P :=
    (E.integrable_productDensity μ i).inf (E.integrable_productDensity μ j)
  unfold Power.pairMass totalOverlap sampleOverlap likelihoodVector
  rw [integral_div, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => h i j)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => h i j)

theorem proposal_score (hμ : ∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) (w : Weights M) :
    (∫ x, Power.pairMass (E.likelihoodVector μ x) * Power.normalized w (E.likelihoodVector μ x)
      ∂(Measure.pi (fun _ : Fin n => (μ : Measure X)))) =
      1 - E.powerIntegral μ ((M : ℝ) + 2) w := by
  let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
  let p := (M : ℝ) + 2
  have hp : 1 ≤ p := by unfold p; linarith [Nat.cast_nonneg (α := ℝ) M]
  let v (x : Sample X n) (i : Fin M) := w.val i * E.productDensity μ i x
  have hv (x : Sample X n) (i : Fin M) : 0 ≤ v x i :=
    mul_nonneg (w.nonnegative i) (E.productDensity_nonneg μ i x)
  have hi (i : Fin M) : Integrable (fun x => v x i) P :=
    (E.integrable_productDensity μ i).const_mul _
  have hsum : Integrable (fun x => ∑ i, v x i) P := integrable_finsetSum _ fun i _ => hi i
  have hm (i : Fin M) : Measurable (fun x => v x i) :=
    measurable_const.mul (E.measurable_productDensity μ i)
  have hm' : Measurable (fun x => Power.norm p (v x)) :=
    (Finset.measurable_sum _ (fun i _ => (hm i).pow_const p)).pow_const p⁻¹
  have hi' : Integrable (fun x => Power.norm p (v x)) P :=
    hsum.mono_nonneg hm'.aestronglyMeasurable
      (.of_forall fun x => Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
        Real.rpow_nonneg (hv x i) p) _)
      (.of_forall fun x => Power.norm_le_sum E.labelsNonempty hp (hv x))
  have he (x : Sample X n) : Power.pairMass (E.likelihoodVector μ x) *
      Power.normalized w (E.likelihoodVector μ x) = (∑ i, v x i) - Power.norm p (v x) :=
    (Power.normalize w (fun i => E.productDensity_nonneg μ i x) E.labelsNonempty).2
  simp_rw [he]
  rw [integral_sub hsum hi', integral_finsetSum _ (fun i _ => hi i)]
  have h (i : Fin M) : (∫ x, v x i ∂P) = w.val i := by
    unfold v
    rw [integral_const_mul, E.integral_productDensity μ hμ i, mul_one]
  simp_rw [h, w.sum_one]
  rfl

end Experiment
end
end MinimaxTesting
