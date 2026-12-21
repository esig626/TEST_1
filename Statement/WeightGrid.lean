import Statement
import Statement.PowerTransform
import Mathlib.Algebra.Order.Floor.Semiring

/-!
A finite grid for the power score. Its construction normalizes nonnegative
integer count vectors. The rounding estimate holds on the boundary of the simplex.
-/

set_option autoImplicit false
open MeasureTheory
open scoped Classical

namespace MinimaxTesting.Experiment
noncomputable section
universe u

variable {X : Type u} [MeasurableSpace X] {n M : ℕ}
variable (E : Experiment X n M)

/-- Normalize the counts, assigning the uniform vector to the all-zero input. -/
def gridWeight {N : ℕ} (c : Fin M → Fin (N+1)) : Weights M :=
  if h : 0 < ∑ i, ((c i).val : ℝ) then
    { val := fun i => ((c i).val : ℝ) / ∑ j, ((c j).val : ℝ)
      nonnegative := fun i => div_nonneg (Nat.cast_nonneg _) h.le
      sum_one := by rw [← Finset.sum_div, div_self h.ne'] }
  else
    { val := fun _ => (M : ℝ)⁻¹
      nonnegative := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
      sum_one := by
        have hM := E.M_ge_two
        have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
        simp [hm] }

def powerGrid (N : ℕ) : Finset (Weights M) :=
  Finset.univ.image (E.gridWeight (N := N))

theorem powerGrid_nonempty (N : ℕ) : (E.powerGrid N).Nonempty := by
  let c : Fin M → Fin (N+1) := fun _ => 0
  exact ⟨E.gridWeight c, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩

theorem powerGrid_card (N : ℕ) : (E.powerGrid N).card ≤ (N+1)^M := by
  unfold powerGrid
  refine Finset.card_image_le.trans ?_
  simp

/-- All coordinates can be rounded with the same one-sided multiplicative bound. -/
theorem powerGrid_round (N : ℕ) (hN : M < N) (w : Weights M) :
    ∃ v ∈ E.powerGrid N, ∀ i, v.val i ≤ (N : ℝ) / ((N : ℝ) - M) * w.val i := by
  have hpos : 0 < (N : ℝ) - M := sub_pos.mpr (by exact_mod_cast hN)
  have hw (i : Fin M) : w.val i ≤ 1 :=
    (Finset.single_le_sum (f := w.val) (fun j _ => w.nonnegative j)
      (Finset.mem_univ i)).trans_eq w.sum_one
  let c (i : Fin M) : Fin (N+1) :=
    ⟨⌊(N : ℝ) * w.val i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
      (mul_le_of_le_one_right (Nat.cast_nonneg N) (hw i)))⟩
  have hlow : (N : ℝ) - M ≤ ∑ i, ((c i).val : ℝ) := by
    have h : (∑ i, (N : ℝ) * w.val i) ≤ ∑ i, (((c i).val : ℝ) + 1) :=
      Finset.sum_le_sum fun i _ => (Nat.lt_floor_add_one ((N : ℝ) * w.val i)).le
    rw [← Finset.mul_sum, w.sum_one, mul_one, Finset.sum_add_distrib] at h
    exact sub_le_iff_le_add.mpr (by simpa using h)
  have hc : 0 < ∑ i, ((c i).val : ℝ) := hpos.trans_le hlow
  refine ⟨E.gridWeight c, Finset.mem_image_of_mem _ (Finset.mem_univ c), fun i => ?_⟩
  rw [gridWeight, dite_eq_left hc]
  change ((c i).val : ℝ) / (∑ j, ((c j).val : ℝ)) ≤ _
  calc
    _ ≤ ((c i).val : ℝ) / ((N : ℝ) - M) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hlow
    _ ≤ ((N : ℝ) * w.val i) / ((N : ℝ) - M) :=
      div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N)
        (w.nonnegative i))) hpos.le
    _ = _ := by rw [div_mul_eq_mul_div]

variable (μ : ProbabilityMeasure X)

theorem powerIntegral_le_factor (v w : Weights M) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, v.val i ≤ c * w.val i) :
    E.powerIntegral μ ((M : ℝ) + 2) v ≤ c * E.powerIntegral μ ((M : ℝ) + 2) w := by
  let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
  let p := (M : ℝ) + 2
  have hp : 1 ≤ p := by unfold p; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hp₀ := zero_le_one.trans hp
  let f (a : Weights M) (x : Sample X n) (i : Fin M) := a.val i * E.productDensity μ i x
  have h₀ (a : Weights M) (x : Sample X n) (i : Fin M) : 0 ≤ f a x i :=
    mul_nonneg (a.nonnegative i) (E.productDensity_nonneg μ i x)
  have hn (a : Weights M) (x : Sample X n) : 0 ≤ Power.norm p (f a x) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (h₀ a x i) p) _
  have hi (a : Weights M) : Integrable (fun x => Power.norm p (f a x)) P := by
    let r (i : Fin M) (x : X) :=
      ((E.R i : Measure X).rnDeriv (μ : Measure X) x).toReal
    have hr (i : Fin M) : Integrable (r i) (μ : Measure X) :=
      integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
    have hsum : Integrable (fun x => ∑ i, f a x i) P :=
      integrable_finsetSum _ fun i _ =>
        (Integrable.fintype_prod (f := fun _ : Fin n => r i) (fun _ => hr i)).const_mul _
    have hm (i : Fin M) : Measurable (fun x => f a x i) :=
      measurable_const.mul (E.measurable_productDensity μ i)
    have hm' : Measurable (fun x => Power.norm p (f a x)) :=
      (Finset.measurable_sum _ (fun i _ => (hm i).pow_const p)).pow_const p⁻¹
    refine (hsum.const_mul ((M : ℝ) ^ p⁻¹)).mono_nonneg hm'.aestronglyMeasurable
      (.of_forall (hn a)) (.of_forall fun x => ?_)
    exact (Power.interpolation E.labelsNonempty hp (h₀ a x)).2.2.trans
      (mul_le_mul_of_nonneg_left (Finset.sup'_le E.labelsNonempty _ fun i hi' =>
        Finset.single_le_sum (f := f a x) (fun j _ => h₀ a x j) hi')
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  unfold powerIntegral
  rw [← integral_const_mul]
  refine integral_mono (hi v) ((hi w).const_mul c) ?_
  intro x
  change Power.norm p (f v x) ≤ c * Power.norm p (f w x)
  have hscale : c * Power.norm p (f w x) = Power.norm p (fun i => c * f w x i) := by
    simpa [p] using Power.norm_scale (show 0 < M + 2 by omega) hc (h₀ w x)
  rw [hscale]
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (h₀ v x i) p)
    _ (inv_nonneg.mpr hp₀)
  refine Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (h₀ v x i) ?_ hp₀
  dsimp only [f]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) (E.productDensity_nonneg μ i x)

/-- The grid incurs a one-sided additive error bounded explicitly in terms of its
resolution. The infimum on the nonempty finite set is a minimum. -/
theorem powerGrid_spec (hμ : ∀ i, (E.R i : Measure X) ≪ (μ : Measure X))
    (N : ℕ) (hN : M < N) :
    (E.powerGrid N).Nonempty ∧
    (E.powerGrid N).card ≤ (N+1)^M ∧
    0 ≤ sInf (E.powerIntegral μ ((M : ℝ) + 2) '' ↑(E.powerGrid N))
      - (1 - E.powerConverse μ ((M : ℝ) + 2)) ∧
    sInf (E.powerIntegral μ ((M : ℝ) + 2) '' ↑(E.powerGrid N))
      - (1 - E.powerConverse μ ((M : ℝ) + 2)) ≤ (M : ℝ) / ((N : ℝ) - M) := by
  let F := E.powerIntegral μ ((M : ℝ) + 2)
  let A := F '' (↑(E.powerGrid N) : Set (Weights M))
  let s := sInf (Set.range F)
  let c := (N : ℝ) / ((N : ℝ) - M)
  have hp : 0 < (N : ℝ) - M := sub_pos.mpr (by exact_mod_cast hN)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_le M).trans_lt hN
  have hc : 0 < c := div_pos hN' hp
  have heq : 1 - E.powerConverse μ ((M : ℝ) + 2) = s := sub_sub_cancel _ _
  have hs : s ≤ 1 := heq.ge.trans (sub_le_self _ (E.powerConverse_finite μ hμ).1.1)
  have hb : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact integral_nonneg fun x => Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (mul_nonneg (v.nonnegative i) (E.productDensity_nonneg μ i x)) _) _
  have hA : A.Nonempty := (Finset.coe_nonempty.mpr (E.powerGrid_nonempty N)).image F
  have hsub : A ⊆ Set.range F := Set.image_subset_range _ _
  have hlo : s ≤ sInf A := le_csInf hA fun _ hx => csInf_le hb (hsub hx)
  have hhi : sInf A / c ≤ s := by
    obtain ⟨w, _⟩ := E.powerGrid_nonempty N
    apply le_csInf ⟨_, Set.mem_range_self w⟩
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu, hround⟩ := E.powerGrid_round N hN v
    have hgu : sInf A ≤ F u :=
      csInf_le (hb.mono hsub) (Set.mem_image_of_mem F hu)
    apply (div_le_iff₀ hc).mpr
    rw [mul_comm]
    exact hgu.trans (E.powerIntegral_le_factor μ u v hc.le hround)
  have hc' : c = 1 + (M : ℝ) / ((N : ℝ) - M) := by
    calc
      c = ((N : ℝ) - M + M) / ((N : ℝ) - M) := by rw [sub_add_cancel]
      _ = _ := by rw [add_div, div_self hp.ne']
  have hu := (div_le_iff₀ hc).mp hhi
  rw [hc', mul_add, mul_one] at hu
  rw [heq]
  exact ⟨E.powerGrid_nonempty N, E.powerGrid_card N, sub_nonneg.mpr hlo,
    sub_le_iff_le_add'.mpr (hu.trans (add_le_add_right
      (mul_le_of_le_one_left (div_nonneg (Nat.cast_nonneg M) hp.le) hs) s))⟩

end
end MinimaxTesting.Experiment
