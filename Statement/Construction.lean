module

public import Statement.Exact
public import Statement.Products
public import Statement.Scalar
public import Statement.Density

/-!
# A uniform recipe at every real order above one

Each k is evaluated as a finite group before the nonnegative series is
summed. The normalisation is removed only after summing pointwise.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MinimaxTesting.Exact
open Expan Products

noncomputable section
universe u

/-- The coefficient is the rising factorial of a − 1 divided by k factorial.
The entries of each finite group are indexed by ordered tuples of labels. -/
def construction : Recipe := recipe binCoeff

theorem correct : Realises.{u} construction := by
  intro X _ n M E μ _ r hr a c w
  obtain ⟨hb, hb2, hseries⟩ := scalar_series a
  refine ⟨admissible binCoeff E μ r hr a c w, fun ha k =>
    benchmark binCoeff μ r a c w k n ha (hb2 ha k), ?_⟩
  let ν := Measure.pi (fun _ : Fin n => μ)
  let := sample_probability E c
  let := mixture_probability E w
  let Z : Sample X n → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (p r c x) ^ a.val * ENNReal.ofReal (q r w x) ^ (1 - a.val)
  have hd := density_formula ν (E.sampleLaw c) (E.mixture w) (p r c) (q r w)
    (p_measurable hr c) (q_measurable hr w) (p_density hr c) (q_density hr w) a
  refine ⟨∫⁻ x, Z x ∂ν, hd.1, ?_, hd.2⟩
  let V := fun (x : Sample X n) (i : Fin n) (j : Fin M) => r j (x i)
  let H := fun x => ∏ i, high (V x i)
  let U := fun (x : Sample X n) (j : Fin M) => ∏ i, ratio (V x i) j
  let Y := fun x => ∑ j, w.val j * U x j
  let A := fun x => ∏ i, high (V x i) * ratio (V x i) c ^ a.val
  let F := fun k x => binCoeff a k * A x * (1 - Y x) ^ k
  have hv : ∀ x i j, 0 ≤ V x i j := fun x i j => (hr j).2.1 (x i)
  have hh (x) : 0 ≤ H x := Finset.prod_nonneg fun i _ => high_nonneg (hv x i)
  have hu (x j) : 0 ≤ U x j :=
    Finset.prod_nonneg fun i _ => ratio_nonneg (hv x i) j
  have hy (x) : 0 ≤ Y x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (w.nonnegative j) (hu x j)
  have hy' (x) : Y x ≤ 1 := by
    refine le_trans (b := ∑ j, w.val j) (Finset.sum_le_sum fun j _ => ?_) w.sum_one.le
    exact mul_le_of_le_one_right (w.nonnegative j) (Finset.prod_le_one₀
      (fun i _ => ratio_nonneg (hv x i) j) (fun i _ => ratio_le_one (hv x i) j))
  have ha (x) : 0 ≤ A x := Finset.prod_nonneg fun i _ =>
    mul_nonneg (high_nonneg (hv x i)) (Real.rpow_nonneg (ratio_nonneg (hv x i) c) _)
  have hf (k x) : 0 ≤ F k x :=
    mul_nonneg (mul_nonneg (hb k) (ha x)) (pow_nonneg (sub_nonneg.mpr (hy' x)) k)
  have hi (k) : Integrable (F k) ν := Expan.integrable binCoeff E μ r hr a c w k
  have hpoint (x) : (∑' k, ENNReal.ofReal (F k x)) = Z x := by
    have hA : A x = H x * U x c ^ a.val := by
      unfold A H U
      rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun i _ =>
        ratio_nonneg (hv x i) c)]
    have hP (j) : p r j x = H x * U x j := by
      unfold H U
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (high_mul_ratio (hv x i) j).symm
    have hQ : q r w x = H x * Y x := by
      unfold q Y
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hP j, mul_left_comm]
    have hsplit (k) : ENNReal.ofReal (F k x) =
        ENNReal.ofReal (A x) * ENNReal.ofReal (binCoeff a k * (1 - Y x) ^ k) := by
      unfold F
      rw [mul_comm (binCoeff a k), mul_assoc, ENNReal.ofReal_mul (ha x)]
    simp_rw [hsplit]
    rw [ENNReal.tsum_mul_left, hseries _ (hy x) (hy' x)]
    have ha0 : 0 < a.val := lt_trans zero_lt_one a.property
    unfold Z
    rw [hA, hP c, hQ, ENNReal.ofReal_mul (hh x), ENNReal.ofReal_mul (hh x),
      ENNReal.ofReal_mul (hh x), ← ENNReal.ofReal_rpow_of_nonneg (hu x c) ha0.le]
    by_cases h0 : ENNReal.ofReal (H x) = 0
    · rw [h0, zero_mul, zero_mul, zero_mul, ENNReal.zero_rpow_of_pos ha0, zero_mul]
    · rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        mul_mul_mul_comm, ← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top, add_sub_cancel,
        ENNReal.rpow_one, mul_assoc]
  let g := fun k => (construction M a c w k).eval μ r n
  have hg (k) : g k = ∫ x, F k x ∂ν := Expan.eval binCoeff E μ r hr a c w k
  have hg0 (k) : 0 ≤ g k := by
    rw [hg]
    exact integral_nonneg (hf k)
  have hz : (∫⁻ x, Z x ∂ν) = ∑' k, ENNReal.ofReal (g k) := by
    have hm (k) : AEMeasurable (fun x => ENNReal.ofReal (F k x)) ν :=
      (hi k).aemeasurable.ennreal_ofReal
    simp_rw [← hpoint]
    rw [lintegral_tsum hm]
    exact tsum_congr fun k => by
      rw [hg, ofReal_integral_eq_lintegral_ofReal (hi k) (ae_of_all _ (hf k))]
  rw [hz]
  refine (EReal.tendsto_coe_ennreal.mpr
    (ENNReal.tendsto_nat_tsum (fun k => ENNReal.ofReal (g k)))).congr' ?_
  refine Eventually.of_forall fun N => ?_
  change ((∑ k ∈ Finset.range N, ENNReal.ofReal (g k)) : ℝ≥0∞) =
    (↑(∑ k ∈ Finset.range N, g k) : EReal)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hg0 k), EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun k _ => hg0 k)]

theorem resolution : Target.{u} := ⟨construction, correct⟩

end
end MinimaxTesting.Exact
end
