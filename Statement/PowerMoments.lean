import Statement
import Statement.PowerRoot
import Statement.PowerScalar
import Statement.Imports.ProductIntegrals

/-! Mixed moments of a bounded vector from individual observations. -/

set_option autoImplicit false
open MeasureTheory Filter Topology

namespace MinimaxTesting.Power

noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {M n p : ℕ}

/-- Each summand uses a single integral on X. Its exponent n encodes the sample size. -/
def letterMoment (μ : Measure X) (f : Fin M → X → ℝ) (w : Weights M) (n p j : ℕ) : ℝ :=
  ∑ c : Fin j → Fin M, (∏ l, w.val (c l) ^ p) *
    (∫ x, ∏ l, f (c l) x ^ p ∂μ) ^ n

/-- Evaluate one polynomial against the mixed moments. -/
def letterPolynomial (μ : Measure X) (f : Fin M → X → ℝ) (w : Weights M)
    (n p : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * letterMoment μ f w n p j

def letterRoot (μ : Measure X) (f : Fin M → X → ℝ) (w : Weights M) (n p : ℕ) : ℝ :=
  limUnder atTop fun k => letterPolynomial μ f w n p (rootPoly p k)

variable {μ : Measure X} [IsProbabilityMeasure μ] {f : Fin M → X → ℝ}
  (hf : ∀ i, Measurable (f i)) (hunit : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
  (w : Weights M)

def powerSum (f : Fin M → X → ℝ) (w : Weights M) (p : ℕ) (x : Sample X n) : ℝ :=
  ∑ i, (w.val i * ∏ l, f i (x l)) ^ p

include hunit in
omit [MeasurableSpace X] in
theorem powerSum_unit (hp : 0 < p) (x : Sample X n) :
    powerSum f w p x ∈ Set.Icc (0 : ℝ) 1 := by
  have h₀ (i : Fin M) : 0 ≤ ∏ l, f i (x l) :=
    Finset.prod_nonneg fun l _ => (hunit i (x l)).1
  have h₁ (i : Fin M) : (∏ l, f i (x l)) ≤ 1 :=
    Finset.prod_le_one₀ (fun l _ => (hunit i (x l)).1) (fun l _ => (hunit i (x l)).2)
  refine ⟨Finset.sum_nonneg (fun i _ => pow_nonneg
    (mul_nonneg (w.nonnegative i) (h₀ i)) p), ?_⟩
  refine le_trans ?_ w.sum_one.le
  apply Finset.sum_le_sum
  intro i hi
  have hw : w.val i ≤ 1 := (Finset.single_le_sum (f := w.val)
    (fun j _ => w.nonnegative j) hi).trans_eq w.sum_one
  have hle := mul_le_of_le_one_right (w.nonnegative i) (h₁ i)
  exact (pow_le_of_le_one (mul_nonneg (w.nonnegative i) (h₀ i))
    (hle.trans hw) hp.ne').trans hle

include hf in
theorem measurable_powerSum (n p : ℕ) : Measurable (powerSum (n := n) f w p) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_const.mul (Finset.measurable_prod _ fun l _ =>
      (hf i).comp (measurable_pi_apply l))).pow_const p

include hf hunit in
theorem letterMoment_eq (n p j : ℕ) :
    letterMoment μ f w n p j =
      ∫ x, powerSum f w p x ^ j ∂(Measure.pi (fun _ : Fin n => μ)) := by
  let g (c : Fin j → Fin M) (x : X) := ∏ l, f (c l) x ^ p
  let a (c : Fin j → Fin M) := ∏ l, w.val (c l) ^ p
  have hg (c : Fin j → Fin M) : Integrable (g c) μ := by
    have hm : Measurable (g c) := Finset.measurable_prod _ fun l _ =>
      (hf (c l)).pow_const _
    exact (integrable_const (1 : ℝ)).mono_nonneg hm.aestronglyMeasurable
      (.of_forall fun x => Finset.prod_nonneg fun l _ => pow_nonneg (hunit (c l) x).1 p)
      (.of_forall fun x => Finset.prod_le_one₀
        (fun l _ => pow_nonneg (hunit (c l) x).1 p)
        (fun l _ => pow_le_one₀ (hunit (c l) x).1 (hunit (c l) x).2))
  have hsum (x : Sample X n) : powerSum f w p x ^ j =
      ∑ c : Fin j → Fin M, a c * ∏ i, g c (x i) := by
    have h := Fintype.prod_sum
      (fun (_ : Fin j) (i : Fin M) => (w.val i * ∏ l, f i (x l)) ^ p)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    refine h.trans (Finset.sum_congr rfl fun c _ => ?_)
    simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow, a, g]
    rw [Finset.prod_comm (f := fun l i => f (c l) (x i) ^ p)]
  have hi (c : Fin j → Fin M) :
      Integrable (fun x : Sample X n => a c * ∏ i, g c (x i))
        (Measure.pi (fun _ : Fin n => μ)) :=
    (Integrable.fintype_prod (f := fun _ : Fin n => g c) (fun _ => hg c)).const_mul _
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun c _ => hi c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_pow, Fintype.card_fin]

include hf hunit in
theorem letterPolynomial_eq (n : ℕ) (hp : 0 < p) (P : Polynomial ℝ) :
    letterPolynomial μ f w n p P =
      ∫ x, P.eval (powerSum f w p x) ∂(Measure.pi (fun _ : Fin n => μ)) := by
  have hi (j : ℕ) : Integrable (fun x => powerSum f w p x ^ j)
      (Measure.pi (fun _ : Fin n => μ)) :=
    (integrable_const (1 : ℝ)).mono_nonneg
      (((measurable_powerSum hf w n p).pow_const j).aestronglyMeasurable)
      (.of_forall fun x => pow_nonneg (powerSum_unit hunit w hp x).1 j)
      (.of_forall fun x => pow_le_one₀ (powerSum_unit hunit w hp x).1
        (powerSum_unit hunit w hp x).2)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (P.coeff j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, letterMoment_eq hf hunit w]

include hf hunit in
theorem letterRoot_eq (n : ℕ) (hp : 0 < p) :
    letterRoot μ f w n p =
      ∫ x, norm (p : ℝ) (fun i => w.val i * ∏ l, f i (x l))
        ∂(Measure.pi (fun _ : Fin n => μ)) := by
  unfold letterRoot
  simp_rw [letterPolynomial_eq hf hunit w n hp]
  apply Tendsto.limUnder_eq
  simp only [integral_eq_setToFun]
  refine tendsto_setToFun_of_dominated_convergence (dominatedFinMeasAdditive_weightedSMul _) (fun _ => (1 : ℝ)) ?_
    (integrable_const _) ?_ ?_
  · intro k
    simp_rw [Polynomial.eval_eq_sum_range]
    exact (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((measurable_powerSum hf w n p).pow_const j)).aestronglyMeasurable
  · intro k
    refine .of_forall fun x => ?_
    obtain ⟨h₀, h₁⟩ := rootPoly_bounds hp (powerSum_unit hunit w hp x) k
    rw [Real.norm_of_nonneg h₀]
    exact h₁.trans (Real.rpow_le_one (powerSum_unit hunit w hp x).1
      (powerSum_unit hunit w hp x).2 (inv_nonneg.mpr (Nat.cast_nonneg _)))
  · refine .of_forall fun x => ?_
    simp only [norm, Real.rpow_natCast]
    exact rootPoly_tendsto hp (powerSum_unit hunit w hp x)

end
end MinimaxTesting.Power

