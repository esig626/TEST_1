import Statement
import Statement.PowerFinite
import Statement.CertificateMean
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Uniform optimality for finite experiments admitting every cyclic shift of the labels. -/

set_option autoImplicit false
open MeasureTheory Finset
open scoped Classical ENNReal

namespace MinimaxTesting.Mask

noncomputable section

variable {M n : ℕ} [NeZero M]

def flat (M : ℕ) [NeZero M] : Weights M where
  val _ := (M : ℝ)⁻¹
  nonnegative _ := by positivity
  sum_one := by simp [NeZero.ne M]

/-- Order zero denotes the maximum. Positive orders denote power norms. -/
def size (p : ℝ) (x : Fin M → ℝ) : ℝ :=
  if p = 0 then univ.sup' univ_nonempty x else Power.norm p x

variable {p : ℝ}

theorem size_scale (a : ℝ) (ha : 0 ≤ a) (x : Fin M → ℝ) (hx : ∀ i, 0 ≤ x i) :
    size p (fun i => a * x i) = a * size p x := by
  unfold size
  split
  · obtain ⟨j, hj, he⟩ := exists_mem_eq_sup' univ_nonempty x
    refine le_antisymm (sup'_le _ _ fun i hi =>
      mul_le_mul_of_nonneg_left (le_sup' x hi) ha) ?_
    rw [he]
    exact le_sup' (fun i => a * x i) hj
  · rename_i hp
    unfold Power.norm
    simp_rw [Real.mul_rpow ha (hx _), ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg ha _)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hx i) _), Real.rpow_rpow_inv ha hp]

theorem size_perm (e : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    size p (fun i => x (e i)) = size p x := by
  unfold size
  split
  · refine le_antisymm (sup'_le _ _ fun i _ => le_sup' _ (mem_univ (e i)))
      (sup'_le _ _ fun i _ => ?_)
    simpa only [Equiv.apply_symm_apply] using le_sup' (s := univ) (fun i => x (e i)) (mem_univ (e.symm i))
  · unfold Power.norm
    rw [Equiv.sum_comp e (fun i => x i ^ p)]

private theorem size_sum_le (hp : p = 0 ∨ 1 ≤ p)
    (f : Fin M → Fin M → ℝ) (hf : ∀ a i, 0 ≤ f a i) (s : Finset (Fin M)) :
    size p (fun i => ∑ a ∈ s, f a i) ≤ ∑ a ∈ s, size p (f a) := by
  by_cases h : p = 0
  · simp only [size, ite_eq_left h]
    exact sup'_le _ _ fun i hi => sum_le_sum fun a _ => le_sup' _ hi
  have h1 := hp.resolve_left h
  simp only [size, ite_eq_right h]
  induction s using Finset.induction with
  | empty => simp [Power.norm, Real.zero_rpow h, Real.zero_rpow (inv_ne_zero h)]
  | @insert a s has ih =>
    simp only [sum_insert has]
    refine le_trans ?_ (add_le_add_right ih _)
    simpa only [Power.norm, one_div] using
      Real.Lp_add_le_of_nonneg univ (f := f a) (g := fun i => ∑ b ∈ s, f b i) h1
        (fun i _ => hf a i) (fun i _ => sum_nonneg fun b _ => hf b i)

variable {X : Type*} [Fintype X]

/-- Objective directly in terms of sample masses. -/
def objective (p : ℝ) (m : Fin M → X → ℝ) (w : Weights M) : ℝ :=
  ∑ x, size p (fun i => w.val i * m i x)

/-- Every prior is allowed, including those supported on a single label. -/
theorem flat_min (hp : p = 0 ∨ 1 ≤ p)
    (m : Fin M → X → ℝ) (hm : ∀ i x, 0 ≤ m i x)
    (T : Fin M → Equiv.Perm X) (hT : ∀ a i x, m (i+a) (T a x) = m i x) (w : Weights M) :
    objective p m (flat M) ≤ objective p m w := by
  let f (x : X) (a i : Fin M) := w.val (i+a) * m i x
  have hf (x a i) : 0 ≤ f x a i := mul_nonneg (w.nonnegative _) (hm _ _)
  have havg (x i) : ∑ a, f x a i = m i x := by
    unfold f
    have hw : (∑ a, w.val (i+a)) = 1 := (Equiv.sum_comp (Equiv.addLeft i) w.val).trans w.sum_one
    rw [← sum_mul, hw, one_mul]
  have hshift (a : Fin M) : ∑ x, size p (f x a) = objective p m w := by
    unfold objective
    rw [← Equiv.sum_comp (T a) (fun x => size p (fun i => w.val i * m i x))]
    apply sum_congr rfl
    intro x _
    rw [← size_perm (Equiv.addRight a) (fun i => w.val i * m i (T a x))]
    simp only [Equiv.coe_addRight, hT]
    rfl
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  calc
    _ ≤ ∑ x, (M : ℝ)⁻¹ * ∑ a, size p (f x a) := by
      refine sum_le_sum fun x _ => ?_
      change size p (fun i => (M : ℝ)⁻¹ * m i x) ≤ _
      rw [size_scale _ (inv_pos.mpr hM).le _ (fun i => hm i x)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hM).le
      simpa only [havg] using size_sum_le hp (f x) (hf x) univ
    _ = _ := by
      rw [← Finset.mul_sum, sum_comm]
      simp only [hshift, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hM.ne']

variable [MeasurableSpace X] [MeasurableSingletonClass X]
variable (E : Experiment X n M)

/-- Products of masses are the singleton probabilities in the frozen sample law. -/
def mass (i : Fin M) (x : Sample X n) : ℝ :=
  ∏ j, (E.R i : Measure X).real {x j}

omit [NeZero M] [Fintype X] [MeasurableSingletonClass X] in
theorem mass_eq (i : Fin M) (x : Sample X n) :
    mass E i x = (E.sampleLaw i).real {x} := by
  rw [measureReal_def, Experiment.sampleLaw, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

private theorem objective_eq (μ : ProbabilityMeasure X)
    (hμ : ∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) (w : Weights M) :
    objective p (mass E) w =
      ∫ x, size p (fun i => w.val i * E.productDensity μ i x)
        ∂Measure.pi (fun _ : Fin n => (μ : Measure X)) := by
  let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
  rw [integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul, ← size_scale _ measureReal_nonneg _
    (fun i => mul_nonneg (w.nonnegative i) (E.productDensity_nonneg μ i x))]
  congr 1
  funext i
  rw [mass_eq, E.sampleLaw_withDensity μ i (hμ i), measureReal_def,
    withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (E.productDensity_nonneg μ i x)]
  rw [measureReal_def]
  ring

/-- The two optimized scores, using the uniform one-observation mixture. -/
def score (p : ℝ) : ℝ :=
  if p = 0 then E.minimaxRisk else E.powerConverse E.meanLaw p

/-- Cyclic translation symmetry suffices for both objectives at all finite sample sizes.
The formula at zero evaluates the minimax risk over unrestricted decision rules. -/
theorem score_eq (hp : p = 0 ∨ 1 ≤ p) (T : Fin M → Equiv.Perm X)
    (hT : ∀ a i x, (E.R (i+a) : Measure X).real {T a x} = (E.R i : Measure X).real {x}) :
    score E p = 1 - objective p (mass E) (flat M) := by
  let U (a : Fin M) : Equiv.Perm (Sample X n) :=
    Equiv.piCongrRight fun _ => T a
  have hU (a i x) : mass E (i+a) (U a x) = mass E i x :=
    prod_congr rfl fun j _ => hT a i (x j)
  have hmin := flat_min hp (mass E) (fun i x =>
    prod_nonneg fun _ _ => measureReal_nonneg) U hU
  have he := objective_eq (p := p) E E.meanLaw E.ac_meanLaw
  unfold score
  split
  · rename_i h
    simp only [size, ite_eq_left h] at he
    change ∀ w, objective p (mass E) w = E.weightedIntegral E.meanLaw w at he
    obtain ⟨v, hv, hr⟩ := E.dual E.meanLaw E.ac_meanLaw
    rw [hr, ← he v]
    exact congrArg (1 - ·) (le_antisymm (by rw [he, he]; exact hv _) (hmin v))
  · rename_i h
    simp only [size, ite_eq_right h] at he
    change ∀ w, objective p (mass E) w = E.powerIntegral E.meanLaw p w at he
    unfold Experiment.powerConverse
    refine congrArg (1 - ·) (IsLeast.csInf_eq ?_)
    refine ⟨⟨flat M, (he _).symm⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    rw [← he]
    exact hmin v

end
end MinimaxTesting.Mask
