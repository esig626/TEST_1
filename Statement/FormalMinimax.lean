import Statement.FormalRules
import Mathlib.Analysis.LocallyConvex.Separation

/-!
Separate the attainable error vectors from the open lower orthant. This directly
gives a least favourable weight vector, even if the rule infimum is not attained.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Classical

namespace MinimaxTesting

noncomputable section

universe u
variable {M : ℕ}

/-- Normalize a separating hyperplane. Every coordinate of its normal is nonnegative
because the open set extends arbitrarily far down each axis. -/
theorem weights_of_separation (A : Set (Fin M → ℝ)) (hne : A.Nonempty)
    (hconv : Convex ℝ A) (r : ℝ) (hdisj : ∀ x ∈ A, ¬ ∀ i, x i < r) :
    ∃ w : Weights M, ∀ x ∈ A, r ≤ ∑ i, w.val i * x i := by
  let B := Set.univ.pi (fun _ : Fin M => Set.Iio r)
  have ho : IsOpen B := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Iio)
  have hc : Convex ℝ B := convex_pi fun _ _ => convex_Iio _
  have hd : Disjoint B A :=
    Set.disjoint_left.mpr fun {x} hx hxA => hdisj x hxA fun i => hx i (Set.mem_univ i)
  obtain ⟨f, t, hlo, hhi⟩ := geometric_hahn_banach_open hc ho hconv hd
  let e (i : Fin M) : Fin M → ℝ := fun j => if i = j then 1 else 0
  let a (i : Fin M) := f (e i)
  have decomp (x : Fin M → ℝ) : f x = ∑ i, a i * x i := by
    calc
      f x = f (∑ i, x i • e i) := congrArg f (pi_eq_sum_univ x)
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, a, mul_comm]
  let y : Fin M → ℝ := fun _ => r - 1
  have hy : f y < t := hlo y (fun _ _ => sub_lt_self r zero_lt_one)
  have ha (i : Fin M) : 0 ≤ a i := by
    by_contra! h
    let b := (f y - t) / a i
    have hb : 0 ≤ b := (div_pos_of_neg_of_neg (sub_neg.mpr hy) h).le
    have hz : y - b • e i ∈ B := by
      intro j _
      change r - 1 - b * e i j < r
      have hj : 0 ≤ e i j := by unfold e; split <;> simp
      exact (sub_le_self _ (mul_nonneg hb hj)).trans_lt (sub_lt_self _ zero_lt_one)
    have ht := hlo _ hz
    rw [map_sub, map_smul, smul_eq_mul] at ht
    change f y - (f y - t) / a i * a i < t at ht
    rw [div_mul_cancel₀ _ h.ne, sub_sub_cancel] at ht
    exact lt_irrefl _ ht
  let S := ∑ i, a i
  have hS : 0 < S := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => ha i) ?_
    intro he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (fun i _ => ha i)).mp he.symm
    have hzero (z : Fin M → ℝ) : f z = 0 := by
      rw [decomp]
      exact Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
    obtain ⟨z, hzA⟩ := hne
    have hlt := hy.trans_le (hhi z hzA)
    rw [hzero, hzero] at hlt
    exact lt_irrefl _ hlt
  refine ⟨⟨fun i => a i / S, fun i => div_nonneg (ha i) hS.le, ?_⟩, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hS.ne'
  intro x hx
  have hr : r ≤ t / S := by
    by_contra! h
    have ht := hlo (fun _ => t / S) (fun _ _ => h)
    rw [decomp, ← Finset.sum_mul] at ht
    change S * (t / S) < t at ht
    rw [mul_div_cancel₀ _ hS.ne'] at ht
    exact lt_irrefl _ ht
  refine hr.trans ?_
  change t / S ≤ ∑ i, a i / S * x i
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← decomp]
  exact div_le_div_of_nonneg_right (hhi x hx) hS.le

namespace Experiment

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (E : Experiment X n M)

def errorVector (K : DecisionRule (Sample X n) M) (c : Fin M) : ℝ :=
  1 - E.alpha K c c

theorem convex_errors : Convex ℝ (Set.range E.errorVector) := by
  rintro _ ⟨K, rfl⟩ _ ⟨L, rfl⟩ a b ha hb hab
  refine ⟨K.combine L a b ha hb hab, ?_⟩
  ext c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, errorVector, alpha,
    DecisionRule.integral_combine]
  linarith

def weightedSuccess (w : Weights M) (K : DecisionRule (Sample X n) M) : ℝ :=
  ∑ c, w.val c * E.alpha K c c

theorem least_favourable :
    ∃ w : Weights M, ∀ K, E.weightedSuccess w K ≤ 1 - E.minimaxRisk := by
  obtain ⟨c, _⟩ := E.labelsNonempty
  have hne : (Set.range E.errorVector).Nonempty :=
    ⟨_, Set.mem_range_self (f := E.errorVector) (DecisionRule.fixed c)⟩
  have hd : ∀ x ∈ Set.range E.errorVector, ¬ ∀ i, x i < E.minimaxRisk := by
    rintro _ ⟨K, rfl⟩ h
    apply (E.minimaxRisk_le_global K).not_gt
    rw [globalError_eq, Finset.sup'_lt_iff]
    exact fun i _ => h i
  obtain ⟨w, hw⟩ := weights_of_separation _ hne E.convex_errors E.minimaxRisk hd
  refine ⟨w, fun K => ?_⟩
  have h := hw (E.errorVector K) (Set.mem_range_self K)
  simp only [errorVector, mul_sub, mul_one, Finset.sum_sub_distrib, w.sum_one] at h
  unfold weightedSuccess
  linarith

theorem weightedSuccess_le_of_global (w : Weights M) (K : DecisionRule (Sample X n) M) :
    1 - E.globalError K ≤ E.weightedSuccess w K := by
  calc
    _ = ∑ i, w.val i * (1 - E.globalError K) := by
      rw [← Finset.sum_mul, w.sum_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by linarith [E.error_le_global K i]) (w.nonnegative i)

end Experiment

end

end MinimaxTesting
