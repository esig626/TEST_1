import Statement
import Statement.FiniteMoments

/-! Stability of a finite moment expansion from inexact scalar integrals. -/

set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting.Power
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {M p : ℕ}

def slot (μ : Measure X) (f : Fin M → X → ℝ) (p j : ℕ) (c : Fin j → Fin M) : ℝ :=
  ∫ x, ∏ l, f (c l) x ^ p ∂μ

def evaluate (w : Weights M) (n p : ℕ) (P : Polynomial ℝ)
    (v : MomentSlots M P.natDegree → ℝ) : ℝ :=
  ∑ j : Fin (P.natDegree+1), P.coeff j.val *
    ∑ c : Fin j.val → Fin M, (∏ l, w.val (c l) ^ p) * v ⟨j,c⟩ ^ n

def magnitude (P : Polynomial ℝ) : ℝ :=
  ∑ j : Fin (P.natDegree+1), |P.coeff j.val|

theorem slot_unit (μ : Measure X) [IsProbabilityMeasure μ] {f : Fin M → X → ℝ}
    (hf : ∀ i, Measurable (f i)) (hu : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (p j : ℕ) (c : Fin j → Fin M) : slot μ f p j c ∈ Set.Icc (0 : ℝ) 1 := by
  let g (x : X) := ∏ l, f (c l) x ^ p
  have h0 (x : X) : 0 ≤ g x := Finset.prod_nonneg fun l _ => pow_nonneg (hu (c l) x).1 _
  have h1 (x : X) : g x ≤ 1 := Finset.prod_le_one₀
    (fun l _ => pow_nonneg (hu (c l) x).1 _) (fun l _ =>
      pow_le_one₀ (hu (c l) x).1 (hu (c l) x).2)
  have hm : Measurable g := Finset.measurable_prod _ fun l _ => (hf (c l)).pow_const _
  have hi : Integrable g μ := (integrable_const (1 : ℝ)).mono_nonneg hm.aestronglyMeasurable
    (.of_forall h0) (.of_forall h1)
  exact ⟨integral_nonneg h0, (integral_mono hi (integrable_const (1 : ℝ)) h1).trans (by simp)⟩

theorem evaluate_error (μ : Measure X) [IsProbabilityMeasure μ] {f : Fin M → X → ℝ}
    (hf : ∀ i, Measurable (f i)) (hu : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (w : Weights M) (n : ℕ) (hp : 0 < p) (P : Polynomial ℝ)
    (v : MomentSlots M P.natDegree → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hv : ∀ a, v a ∈ Set.Icc (0 : ℝ) 1 ∧ |v a - slot μ f p a.1.val a.2| ≤ ρ) :
    |evaluate w n p P v - letterPolynomial μ f w n p P| ≤ magnitude P * (ρ * n) := by
  unfold evaluate letterPolynomial magnitude
  rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro j _
  rw [← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  let a (c : Fin j.val → Fin M) := ∏ l, w.val (c l) ^ p
  have ha (c : Fin j.val → Fin M) : 0 ≤ a c :=
    Finset.prod_nonneg fun l _ => pow_nonneg (w.nonnegative _) _
  have hsum : ∑ c, a c ≤ 1 := by
    have h := Fintype.prod_sum (fun (_ : Fin j.val) (i : Fin M) => w.val i ^ p)
    unfold a
    rw [← h]
    refine Finset.prod_le_one₀ (fun _ _ =>
      Finset.sum_nonneg fun i _ => pow_nonneg (w.nonnegative _) _) ?_
    intro _ _
    refine le_trans (Finset.sum_le_sum ?_) w.sum_one.le
    intro i hi
    exact pow_le_of_le_one (w.nonnegative _) ((Finset.single_le_sum (f := w.val)
      (fun l _ => w.nonnegative l) hi).trans_eq w.sum_one) hp.ne'
  unfold letterMoment
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (mul_le_of_le_one_left (mul_nonneg hρ (Nat.cast_nonneg n)) hsum)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (ha c)]
  apply mul_le_mul_of_nonneg_left _ (ha c)
  obtain ⟨⟨hv0,hv1⟩,hd⟩ := hv ⟨j,c⟩
  obtain ⟨hs0,hs1⟩ := slot_unit μ hf hu p j.val c
  have h := abs_pow_sub_pow_le (v ⟨j,c⟩) (slot μ f p j.val c) n
  rw [abs_of_nonneg hv0, abs_of_nonneg hs0] at h
  exact h.trans ((mul_le_of_le_one_right
    (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (pow_le_one₀ (le_max_of_le_left hv0) (max_le hv1 hs1))).trans
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)))

end
end MinimaxTesting.Power
