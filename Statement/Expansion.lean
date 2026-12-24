module

public import Statement.Exact
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite groups in the exact Rényi series

For a given scalar coefficient sequence, flatten the finite sum over lengths
and ordered tuples to the index type required by the frozen statement. The
group has a nonnegative integral representation for nonnegative coefficients.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology

namespace MinimaxTesting.Exact.Expan

noncomputable section

universe u

variable {X : Type u} [MeasurableSpace X] {M n l : ℕ}

/-- Maximum of the finite vector of density values. -/
def high (v : Fin M → ℝ) : ℝ := sSup (Set.range v)

/-- Lean real division gives zero even when the maximum vanishes. -/
def ratio (v : Fin M → ℝ) (j : Fin M) : ℝ := v j / high v

variable {v : Fin M → ℝ}

theorem high_nonneg (hv : ∀ j, 0 ≤ v j) : 0 ≤ high v := by
  apply Real.sSup_nonneg
  rintro _ ⟨j, rfl⟩
  exact hv j

theorem le_high (v : Fin M → ℝ) (j : Fin M) : v j ≤ high v :=
  le_csSup (Set.finite_range v).bddAbove ⟨j, rfl⟩

theorem ratio_nonneg (hv : ∀ j, 0 ≤ v j) (j : Fin M) : 0 ≤ ratio v j :=
  div_nonneg (hv j) (high_nonneg hv)

theorem ratio_le_one (hv : ∀ j, 0 ≤ v j) (j : Fin M) : ratio v j ≤ 1 :=
  div_le_one_of_le₀ (le_high v j) (high_nonneg hv)

theorem high_mul_ratio (hv : ∀ j, 0 ≤ v j) (j : Fin M) : high v * ratio v j = v j := by
  by_cases h : high v = 0
  · rw [h, zero_mul]
    exact le_antisymm (hv j) ((le_high v j).trans_eq h)
  · exact mul_div_cancel₀ _ h

theorem high_measurable {r : Fin M → X → ℝ} (hr : ∀ j, Measurable (r j)) :
    Measurable (fun x => high (fun j => r j x)) := Measurable.iSup hr

theorem ratio_measurable {r : Fin M → X → ℝ} (hr : ∀ j, Measurable (r j)) (j : Fin M) :
    Measurable (fun x => ratio (fun t => r t x) j) := (hr j).div (high_measurable hr)

/-- The term indexed by the length and the ordered tuple. -/
def entry (a : Order) (c : Fin M) (J : Fin l → Fin M) (v : Fin M → ℝ) : ℝ :=
  high v * ratio v c ^ a.val * ∏ i, ratio v (J i)

theorem entry_nonneg (hv : ∀ j, 0 ≤ v j) (a : Order) (c : Fin M) (J : Fin l → Fin M) :
    0 ≤ entry a c J v :=
  mul_nonneg (mul_nonneg (high_nonneg hv) (Real.rpow_nonneg (ratio_nonneg hv c) _))
    (Finset.prod_nonneg fun _ _ => ratio_nonneg hv _)

theorem entry_le (hv : ∀ j, 0 ≤ v j) (a : Order) (c : Fin M) (J : Fin l → Fin M) :
    entry a c J v ≤ v c := by
  have h : 1 < a.val := a.property
  refine le_trans (mul_le_of_le_one_right
    (mul_nonneg (high_nonneg hv) (Real.rpow_nonneg (ratio_nonneg hv c) a.val))
    (Finset.prod_le_one₀ (fun i _ => ratio_nonneg hv (J i)) (fun i _ => ratio_le_one hv (J i)))) ?_
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_le_one (ratio_nonneg hv c) (ratio_le_one hv c) h.le)
    (high_nonneg hv)).trans_eq (high_mul_ratio hv c)

theorem density_integrable {E : Experiment X n M} {μ : Measure X} {r : Fin M → X → ℝ}
    (hr : Densities E μ r) (j : Fin M) : Integrable (r j) μ := by
  refine ⟨(hr j).1.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ (hr j).2.1)).mpr ?_⟩
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    (hr j).2.2, measure_univ]
  exact ENNReal.one_lt_top

theorem entry_integrable {E : Experiment X n M} {μ : Measure X} {r : Fin M → X → ℝ}
    (hr : Densities E μ r) (a : Order) (c : Fin M) (J : Fin l → Fin M) :
    Integrable (fun x => entry a c J (fun j => r j x)) μ := by
  have hm : ∀ j, Measurable (r j) := fun j => (hr j).1
  have hm' : Measurable (fun x => entry a c J (fun j => r j x)) :=
    ((high_measurable hm).mul ((ratio_measurable hm c).pow measurable_const)).mul
      (Finset.measurable_prod _ fun i _ => ratio_measurable hm (J i))
  apply (density_integrable hr c).mono' hm'.aestronglyMeasurable
  refine ae_of_all μ fun x => ?_
  have h : ∀ j, 0 ≤ r j x := fun j => (hr j).2.1 x
  rw [Real.norm_eq_abs, abs_of_nonneg (entry_nonneg h a c J)]
  exact entry_le h a c J

/-- Every possible ordered tuple, including the empty tuple. -/
abbrev Cell (M k : ℕ) := Σ t : Fin (k + 1), Fin t.val → Fin M

def scalar (d : ℝ) (k : ℕ) (w : Weights M) (J : Fin l → Fin M) : ℝ :=
  d * ((-1 : ℝ) ^ l * (Nat.choose k l : ℝ)) * ∏ i, w.val (J i)

/-- Flatten the grouped expression using the standard finite enumeration. -/
def recipe (b : Order → ℕ → ℝ) : Recipe := fun M a c w k =>
  let e := (Fintype.equivFin (Cell M k)).symm
  { width := Fintype.card (Cell M k)
    coeff := fun i => scalar (b a k) k w (e i).2
    kernel := fun i => entry a c (e i).2 }

theorem admissible (b : Order → ℕ → ℝ) (E : Experiment X n M) (μ : Measure X)
    (r : Fin M → X → ℝ) (hr : Densities E μ r) (a : Order) (c : Fin M) (w : Weights M)
    (k : ℕ) : (recipe b M a c w k).admissible μ r := by
  intro i
  exact entry_integrable hr a c ((Fintype.equivFin (Cell M k)).symm i).2

theorem expand (b : Order → ℕ → ℝ) (a : Order) (c : Fin M) (w : Weights M) (k : ℕ)
    (F : ((Fin M → ℝ) → ℝ) → ℝ) :
    (∑ i, (recipe b M a c w k).coeff i * F ((recipe b M a c w k).kernel i)) =
      ∑ t ∈ Finset.range (k + 1), ∑ J : Fin t → Fin M,
        scalar (b a k) k w J * F (entry a c J) := by
  let G : Cell M k → ℝ := fun p => scalar (b a k) k w p.2 * F (entry a c p.2)
  exact ((Fintype.equivFin (Cell M k)).symm.sum_comp G).trans
    ((Fintype.sum_sigma G).trans (Finset.sum_range (n := k + 1) (fun t =>
      ∑ J : Fin t → Fin M, scalar (b a k) k w J * F (entry a c J))).symm)

theorem entry_two (a : Order) (c : Fin M) (J : Fin l → Fin M) (v : Fin M → ℝ)
    (ha : a.val = 2) :
    entry a c J v = if high v = 0 then 0 else
      (v c ^ 2 * ∏ i, v (J i)) / high v ^ (l + 1) := by
  unfold entry ratio
  rw [ha, Real.rpow_two]
  split
  · next h => rw [h, zero_mul, zero_mul]
  · next h =>
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        div_pow, pow_succ (high v) l]
      field_simp

theorem benchmark (b : Order → ℕ → ℝ) (μ : Measure X) (r : Fin M → X → ℝ) (a : Order)
    (c : Fin M) (w : Weights M) (k n : ℕ) (ha : a.val = 2) (hb : b a k = 1) :
    (recipe b M a c w k).eval μ r n = orderTwoGroup μ r c w k n := by
  unfold Group.eval orderTwoGroup
  rw [expand b a c w k (fun f => (∫ x, f (fun j => r j x) ∂μ) ^ n)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  simp only [scalar, hb, one_mul, mul_assoc, entry_two a c J _ ha, high]
  rfl

theorem pointwise (b : Order → ℕ → ℝ) (a : Order) (c : Fin M) (w : Weights M) (k : ℕ)
    (V : Fin n → Fin M → ℝ) :
    (∑ t, (recipe b M a c w k).coeff t * ∏ i, (recipe b M a c w k).kernel t (V i)) =
    b a k * (∏ i, high (V i) * ratio (V i) c ^ a.val) *
      (1 - ∑ j, w.val j * ∏ i, ratio (V i) j) ^ k := by
  rw [expand b a c w k (fun f => ∏ i, f (V i)), sub_eq_add_neg, add_comm (1 : ℝ),
    add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [one_pow, mul_one, ← neg_one_mul, mul_pow, Fintype.sum_pow, Finset.mul_sum,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  unfold scalar entry
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib (f := fun i => w.val (J i)),
    Finset.prod_comm (f := fun i j => ratio (V i) (J j))]
  ring

theorem sample_integrable (g : Group M) {μ : Measure X} [SigmaFinite μ] {r : Fin M → X → ℝ}
    (hg : g.admissible μ r) (n : ℕ) (t : Fin g.width) :
    Integrable (fun x : Sample X n => g.coeff t * ∏ i, g.kernel t (fun j => r j (x i)))
      (Measure.pi (fun _ : Fin n => μ)) :=
  (Integrable.fintype_prod (μ := fun _ : Fin n => μ)
    (f := fun _ x => g.kernel t (fun j => r j x)) (fun _ => hg t)).const_mul _

theorem integrable (b : Order → ℕ → ℝ) (E : Experiment X n M) (μ : Measure X)
    [SigmaFinite μ] (r : Fin M → X → ℝ) (hr : Densities E μ r) (a : Order) (c : Fin M)
    (w : Weights M) (k : ℕ) :
    Integrable (fun x : Sample X n =>
      b a k * (∏ i, high (fun j => r j (x i)) * ratio (fun j => r j (x i)) c ^ a.val) *
        (1 - ∑ j, w.val j * ∏ i, ratio (fun t => r t (x i)) j) ^ k)
      (Measure.pi (fun _ : Fin n => μ)) := by
  have he := fun x : Sample X n => pointwise b a c w k (fun i j => r j (x i))
  simp_rw [← he]
  exact integrable_finsetSum _ fun t _ =>
    sample_integrable _ (admissible b E μ r hr a c w k) n t

theorem eval (b : Order → ℕ → ℝ) (E : Experiment X n M) (μ : Measure X)
    [SigmaFinite μ] (r : Fin M → X → ℝ) (hr : Densities E μ r) (a : Order) (c : Fin M)
    (w : Weights M) (k : ℕ) :
    (recipe b M a c w k).eval μ r n =
    ∫ x : Sample X n,
      b a k * (∏ i, high (fun j => r j (x i)) * ratio (fun j => r j (x i)) c ^ a.val) *
        (1 - ∑ j, w.val j * ∏ i, ratio (fun t => r t (x i)) j) ^ k
      ∂Measure.pi (fun _ : Fin n => μ) := by
  have he := fun x : Sample X n => pointwise b a c w k (fun i j => r j (x i))
  simp_rw [← he]
  rw [integral_finsetSum _ (fun t _ => sample_integrable _ (admissible b E μ r hr a c w k) n t)]
  apply Finset.sum_congr rfl
  intro t _
  rw [integral_const_mul, integral_fintype_prod_eq_pow (ι := Fin n)
    (fun x => (recipe b M a c w k).kernel t (fun j => r j x)), Fintype.card_fin]

end

end MinimaxTesting.Exact.Expan

end
