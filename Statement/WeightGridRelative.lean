import Statement
import Statement.WeightGrid

/-!
Relative approximations on the same rational simplex grid for the power score
and its complement, using ceilings for one comparison and floors for the other.
-/

set_option autoImplicit false
open MeasureTheory
open scoped Classical

namespace MinimaxTesting
noncomputable section
universe u

variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

/-- On nonnegative vectors the power norm is at most the sum. -/
theorem Power.norm_le_sum (hne : (Finset.univ : Finset (Fin M)).Nonempty)
    {p : ℝ} (hp : 1 ≤ p) {u : Fin M → ℝ} (hu : ∀ i, 0 ≤ u i) :
    Power.norm p u ≤ ∑ i, u i := by
  let m := Finset.univ.sup' hne u
  let q := ∑ i, u i
  have hm : 0 ≤ m := by
    obtain ⟨i, hi⟩ := hne
    exact (hu i).trans (Finset.le_sup' u hi)
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => hu i
  have hmq : m ≤ q := Finset.sup'_le hne _ fun i hi =>
    Finset.single_le_sum (f := u) (fun j _ => hu j) hi
  have ha := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)
  have hb := inv_nonneg.mpr (zero_le_one.trans hp)
  calc
    _ ≤ m ^ (1 - p⁻¹) * q ^ p⁻¹ := (Power.interpolation hne hp hu).2.1
    _ ≤ q ^ (1 - p⁻¹) * q ^ p⁻¹ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hm hmq ha) (Real.rpow_nonneg hq _)
    _ = q := by rw [← Real.rpow_add_of_nonneg hq ha hb, sub_add_cancel, Real.rpow_one]

namespace Experiment

variable (E : Experiment X n M)

/-- Normalized ceilings retain a fixed fraction of every coordinate. -/
theorem powerGrid_ceil (N : ℕ) (hN : 0 < N) (w : Weights M) :
    ∃ v ∈ E.powerGrid N, ∀ i, (N : ℝ) / ((N : ℝ) + M) * w.val i ≤ v.val i := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hw (i : Fin M) : w.val i ≤ 1 :=
    (Finset.single_le_sum (f := w.val) (fun j _ => w.nonnegative j)
      (Finset.mem_univ i)).trans_eq w.sum_one
  let c (i : Fin M) : Fin (N+1) :=
    ⟨⌈(N : ℝ) * w.val i⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr
      (mul_le_of_le_one_right hpos.le (hw i)))⟩
  have hsum : (∑ i, (N : ℝ) * w.val i) = N := by
    rw [← Finset.mul_sum, w.sum_one, mul_one]
  have hc : 0 < (∑ i, ((c i).val : ℝ)) := by
    apply lt_of_lt_of_le (hpos.trans_eq hsum.symm)
    exact Finset.sum_le_sum fun i _ => Nat.le_ceil _
  have hhigh : (∑ i, ((c i).val : ℝ)) ≤ (N : ℝ) + M := by
    calc
      _ ≤ ∑ i, ((N : ℝ) * w.val i + 1) := Finset.sum_le_sum fun i _ =>
        (Nat.ceil_lt_add_one (mul_nonneg hpos.le (w.nonnegative i))).le
      _ = _ := by rw [Finset.sum_add_distrib, hsum]; simp
  refine ⟨E.gridWeight c, Finset.mem_image_of_mem _ (Finset.mem_univ c), fun i => ?_⟩
  rw [gridWeight, dite_eq_left hc, div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (Nat.le_ceil ((N : ℝ) * w.val i))
    (hc.le.trans hhigh)).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc hhigh)

variable (μ : ProbabilityMeasure X)
variable (hμ : ∀ i, (E.R i : Measure X) ≪ (μ : Measure X))

include hμ in
/-- Coordinatewise domination of weights transfers to the complement of
the integrated power score. -/
theorem powerIntegral_complement (v w : Weights M) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, c * w.val i ≤ v.val i) :
    c * (1 - E.powerIntegral μ ((M : ℝ) + 2) w) ≤
      1 - E.powerIntegral μ ((M : ℝ) + 2) v := by
  let P := Measure.pi (fun _ : Fin n => (μ : Measure X))
  let p := (M : ℝ) + 2
  have hp : 1 ≤ p := by unfold p; linarith [Nat.cast_nonneg (α := ℝ) M]
  let f (x : Sample X n) (i : Fin M) := w.val i * E.productDensity μ i x
  let g (x : Sample X n) (i : Fin M) := (v.val i - c * w.val i) * E.productDensity μ i x
  let F (x : Sample X n) := Power.norm p (f x)
  let G (x : Sample X n) := ∑ i, g x i
  let V (x : Sample X n) := Power.norm p (fun i => v.val i * E.productDensity μ i x)
  have hf (x : Sample X n) (i : Fin M) : 0 ≤ f x i :=
    mul_nonneg (w.nonnegative i) (E.productDensity_nonneg μ i x)
  have hg (x : Sample X n) (i : Fin M) : 0 ≤ g x i :=
    mul_nonneg (sub_nonneg.mpr (h i)) (E.productDensity_nonneg μ i x)
  have hd (i : Fin M) : Integrable (E.productDensity μ i) P := by
    have hi : Integrable (fun _ => (1 : ℝ)) (E.sampleLaw i) := integrable_const _
    rw [E.sampleLaw_withDensity μ i (hμ i),
      integrable_withDensity_iff_integrable_smul' (E.measurable_productDensity μ i).ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    simpa only [P, smul_eq_mul, ENNReal.toReal_ofReal (E.productDensity_nonneg μ i _),
      mul_one] using hi
  have hm (i : Fin M) : (∫ x, E.productDensity μ i x ∂P) = 1 := by
    have he : (∫ _x, (1 : ℝ) ∂(E.sampleLaw i)) = 1 := by simp
    rw [E.sampleLaw_withDensity μ i (hμ i), integral_withDensity_eq_integral_toReal_smul
      (E.measurable_productDensity μ i).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      at he
    simpa only [P, smul_eq_mul, ENNReal.toReal_ofReal (E.productDensity_nonneg μ i _),
      mul_one] using he
  have hiF : Integrable F P := by
    have hsum : Integrable (fun x => ∑ i, f x i) P :=
      integrable_finsetSum _ fun i _ => (hd i).const_mul _
    have hm' (i : Fin M) : Measurable (fun x => f x i) :=
      measurable_const.mul (E.measurable_productDensity μ i)
    have hMF : Measurable F :=
      (Finset.measurable_sum _ (fun i _ => (hm' i).pow_const p)).pow_const p⁻¹
    exact hsum.mono_nonneg hMF.aestronglyMeasurable
      (.of_forall fun x => Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
        Real.rpow_nonneg (hf x i) p) _)
      (.of_forall fun x => Power.norm_le_sum E.labelsNonempty hp (hf x))
  have hig (i : Fin M) : Integrable (fun x => g x i) P := (hd i).const_mul _
  have hiG : Integrable G P := integrable_finsetSum _ fun i _ => hig i
  have hG : (∫ x, G x ∂P) = 1 - c := by
    unfold G
    rw [integral_finsetSum _ (fun i _ => hig i)]
    simp only [g, integral_const_mul, hm, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
      w.sum_one, v.sum_one]
  have hpoint (x : Sample X n) : V x ≤ c * F x + G x := by
    have hadd : (fun i => v.val i * E.productDensity μ i x) =
        fun i => c * f x i + g x i := by
      funext i
      unfold f g
      ring
    have hscale : c * F x = Power.norm p (fun i => c * f x i) := by
      simpa [F,p] using Power.norm_scale (show 0 < M + 2 by omega) hc (hf x)
    unfold V
    rw [hadd, hscale]
    refine le_trans ?_ (add_le_add_right (Power.norm_le_sum E.labelsNonempty hp (hg x)) _)
    simpa only [Power.norm, one_div] using Real.Lp_add_le_of_nonneg
      (s := Finset.univ) (f := fun i => c * f x i) (g := g x) hp
      (fun i _ => mul_nonneg hc (hf x i)) (fun i _ => hg x i)
  have hint : (∫ x, V x ∂P) ≤ ∫ x, c * F x + G x ∂P :=
    integral_mono_of_nonneg (.of_forall fun x => Real.rpow_nonneg
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg
        (mul_nonneg (v.nonnegative i) (E.productDensity_nonneg μ i x)) p) _)
      ((hiF.const_mul c).add hiG) (.of_forall hpoint)
  rw [integral_add (hiF.const_mul c) hiG, integral_const_mul, hG] at hint
  change c * (1 - ∫ x, F x ∂P) ≤ 1 - ∫ x, V x ∂P
  linarith

/-- The power converse restricted to normalized count vectors. -/
def powerGridConverse (N : ℕ) : ℝ :=
  1 - sInf (E.powerIntegral μ ((M : ℝ) + 2) '' ↑(E.powerGrid N))

include hμ in
/-- The two relative inequalities use different witnesses in the same grid. -/
theorem powerGrid_relative (N : ℕ) (hN : M < N) :
    let t := E.powerConverse μ ((M : ℝ) + 2)
    let y := E.powerGridConverse μ N
    y ≤ t ∧
    (N : ℝ) / ((N : ℝ) + M) * t ≤ y ∧
    1 - y ≤ (N : ℝ) / ((N : ℝ) - M) * (1 - t) := by
  let F := E.powerIntegral μ ((M : ℝ) + 2)
  let A := F '' (↑(E.powerGrid N) : Set (Weights M))
  let s := sInf (Set.range F)
  let g := sInf A
  let a := (N : ℝ) / ((N : ℝ) + M)
  let b := (N : ℝ) / ((N : ℝ) - M)
  have hp : 0 < (N : ℝ) - M := sub_pos.mpr (by exact_mod_cast hN)
  have hN₀ : 0 < N := (Nat.zero_le M).trans_lt hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN₀
  have ha : 0 < a := div_pos hN' (add_pos_of_pos_of_nonneg hN' (Nat.cast_nonneg _))
  have hb : 0 < b := div_pos hN' hp
  have hA : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact integral_nonneg fun x => Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (mul_nonneg (v.nonnegative i) (E.productDensity_nonneg μ i x)) _) _
  have hne : (Set.range F).Nonempty := by
    obtain ⟨w, _⟩ := E.powerGrid_nonempty N
    exact ⟨_, Set.mem_range_self w⟩
  have hlo : s ≤ g := by
    have h := (E.powerGrid_spec μ hμ N hN).2.2.1
    rw [powerConverse, sub_sub_cancel] at h
    exact sub_nonneg.mp h
  have hceil : (g - (1 - a)) / a ≤ s := by
    apply le_csInf hne
    rintro _ ⟨w, rfl⟩
    obtain ⟨v, hv, hround⟩ := E.powerGrid_ceil N hN₀ w
    have hgv : g ≤ F v := csInf_le hA (Set.mem_image_of_mem F hv)
    have hfrac : a * (1 - F w) ≤ 1 - F v := E.powerIntegral_complement μ hμ v w ha.le hround
    apply (div_le_iff₀ ha).mpr
    linarith
  have hfloor : g / b ≤ s := by
    apply le_csInf hne
    rintro _ ⟨w, rfl⟩
    obtain ⟨v, hv, hround⟩ := E.powerGrid_round N hN w
    have hgv : g ≤ F v := csInf_le hA (Set.mem_image_of_mem F hv)
    apply (div_le_iff₀ hb).mpr
    rw [mul_comm]
    exact hgv.trans (E.powerIntegral_le_factor μ v w hb.le hround)
  change 1 - g ≤ 1 - s ∧ a * (1 - s) ≤ 1 - g ∧
    1 - (1 - g) ≤ b * (1 - (1 - s))
  rw [sub_sub_cancel, sub_sub_cancel, mul_comm b]
  exact ⟨sub_le_sub_left hlo _, by linarith [(div_le_iff₀ ha).mp hceil],
    (div_le_iff₀ hb).mp hfloor⟩

include hμ in
/-- The relative comparison controls the finite-test margin without prior
knowledge of the risk, including at zero risk. -/
theorem powerGrid_loss (N : ℕ) (hN : 4 * M^2 ≤ N) :
    let t := E.powerConverse μ ((M : ℝ) + 2)
    let y := E.powerGridConverse μ N
    y ≤ t ∧ t - y ≤ E.minimaxRisk / (4 * M) := by
  intro t y
  have hM := E.M_ge_two
  have hMN : M < N := by nlinarith
  obtain ⟨hlo,hceil,_⟩ := E.powerGrid_relative μ hμ N hMN
  have ht : t ≤ E.minimaxRisk := (E.powerConverse_finite μ hμ).2.2.1
  have ht₀ : 0 ≤ t := (E.powerConverse_finite μ hμ).1.1
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hn : 4 * (M : ℝ)^2 ≤ N := by exact_mod_cast hN
  have hden : 0 < (N : ℝ) + M := by positivity
  have hfactor : (M : ℝ) / ((N : ℝ) + M) ≤ 1 / (4 * M) := by
    rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith
  have hid : (N : ℝ) / ((N : ℝ) + M) + (M : ℝ) / ((N : ℝ) + M) = 1 := by
    rw [← add_div, div_self hden.ne']
  refine ⟨hlo, ?_⟩
  calc
    t - y ≤ (M : ℝ) / ((N : ℝ) + M) * t := by
      change (N : ℝ) / ((N : ℝ) + M) * t ≤ y at hceil
      linarith [congrArg (fun z => z * t) hid]
    _ ≤ (1 / (4 * (M : ℝ))) * E.minimaxRisk :=
      mul_le_mul hfactor ht ht₀ (by positivity)
    _ = _ := by rw [div_mul_eq_mul_div, one_mul]

end Experiment
end
end MinimaxTesting
