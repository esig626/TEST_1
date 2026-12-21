import Statement
import Statement.Transfer
import Statement.Formal
import Statement.PowerTransform

/-!
A sequence of arbitrary experiments can be represented by the three real
quantities in each row. Only their eventual realizability is needed.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
namespace MinimaxTesting.Transfer
noncomputable section

/-- For positive n and 0 ≤ x ≤ 1, this is −log(x)/n with value ∞ at zero. -/
def decay (x : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  if 0 < x n then ENNReal.ofReal (-Real.log (x n) / n) else ∞

def matching (x y : ℕ → ℝ) : Prop :=
  liminf (decay x) atTop = liminf (decay y) atTop ∧
  limsup (decay x) atTop = limsup (decay y) atTop

theorem factor_two {x y : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, x n ≤ y n ∧ y n ≤ 2 * x n ∧ y n ≤ 1) :
    matching x y := by
  let d (n : ℕ) := ENNReal.ofReal (Real.log 2 / n)
  have hd : Tendsto d atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => Real.log 2 / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  have hp : ∀ᶠ n in atTop, decay y n ≤ decay x n ∧ decay x n ≤ (decay y + d) n := by
    filter_upwards [h] with n hn
    obtain ⟨hxy,hyx,hy⟩ := hn
    by_cases hx : 0 < x n
    · have hy' := hx.trans_le hxy
      simp only [Pi.add_apply, decay, ite_eq_left hx, ite_eq_left hy', d]
      have hlog := Real.log_le_log hy' hyx
      rw [Real.log_mul (by norm_num) hx.ne'] at hlog
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h3 : 0 ≤ - Real.log (y n) := neg_nonneg.mpr (Real.log_nonpos hy'.le hy)
      rw [← ENNReal.ofReal_add (div_nonneg h3 (Nat.cast_nonneg n))
        (div_nonneg h2 (Nat.cast_nonneg n)), ← add_div]
      exact ⟨ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (neg_le_neg (Real.log_le_log hx hxy)) (Nat.cast_nonneg n)),
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))⟩
    · have hy' : ¬ 0 < y n := by linarith
      simp [decay, hx, hy']
  have h₁ := hp.mono fun _ hi => hi.1
  have h₂ := hp.mono fun _ hi => hi.2
  exact ⟨le_antisymm ((liminf_le_liminf h₂).trans_eq
      (ENNReal.liminf_add_of_right_tendsto_zero hd _)) (liminf_le_liminf h₁),
    le_antisymm ((limsup_le_limsup h₂).trans_eq
      (ENNReal.limsup_add_of_right_tendsto_zero hd _)) (limsup_le_limsup h₁)⟩

universe u

/-- A legal row with a common dominating law. The spaces, their measurable
structures, the laws, the label counts and dominators may all depend on n. -/
def Row (n : ℕ) (r b t : ℝ) : Prop :=
  ∃ (X : Type u) (_ : MeasurableSpace X) (M : ℕ) (E : Experiment X n M)
    (μ : ProbabilityMeasure X), (∀ c, (E.R c : Measure X) ≪ (μ : Measure X)) ∧
    r = E.minimaxRisk ∧ b = E.mixtureConverse ∧ t = E.transformedConverse μ

theorem row_bounds {n : ℕ} {r b t : ℝ} (h : Row.{u} n r b t) :
    Accurate r b ∧ Accurate r t ∧ 1 - t ≤ 2 * (1 - r) ∧
    1 - Real.sqrt (1 - b) ≤ t ∧ t ≤ 1 - (1 - b)^2 := by
  obtain ⟨X,ms,M,E,μ,hμ,rfl,rfl,rfl⟩ := h
  rw [E.transformedConverse_eq μ]
  obtain ⟨_,hB,hB',_⟩ := mixtureProof E
  obtain ⟨_,ht,ht',hs⟩ := E.powerConverse_finite μ hμ
  have h₁ := E.minimaxRisk_mem
  have h₂ : Accurate E.minimaxRisk E.mixtureConverse := ⟨h₁.1,h₁.2,hB',hB⟩
  have h₃ := mul_nonneg (Real.sqrt_nonneg (1 - E.minimaxRisk)) h₁.1
  have h₄ := Real.sqrt_le_sqrt (sub_le_sub_left hB 1)
  refine ⟨h₂, ⟨h₁.1,h₁.2,by linarith,ht'⟩,hs,?_,ht'.trans (interval h₂).2.2.1⟩
  linarith

theorem tests {r b t : ℕ → ℝ} (h : ∀ᶠ n in atTop, Row.{u} n (r n) (b n) (t n)) :
    matching b r ∧ matching t r ∧ matching (fun n => 1 - r n) (fun n => 1 - t n) ∧
    ((Tendsto r atTop (𝓝 0) ↔ Tendsto b atTop (𝓝 0)) ∧
     (Tendsto r atTop (𝓝 1) ↔ Tendsto b atTop (𝓝 1))) ∧
    ((Tendsto r atTop (𝓝 0) ↔ Tendsto t atTop (𝓝 0)) ∧
     (Tendsto r atTop (𝓝 1) ↔ Tendsto t atTop (𝓝 1))) := by
  have hb := h.mono fun _ hi => (row_bounds hi).1
  have ht := h.mono fun _ hi => (row_bounds hi).2.1
  have err (v : ℕ → ℝ) (hv : ∀ᶠ n in atTop, Accurate (r n) (v n)) : matching v r := by
    apply factor_two
    filter_upwards [hv] with n hn
    exact ⟨hn.2.2.2, by nlinarith [(interval hn).2.2.1, sq_nonneg (v n)], hn.2.1⟩
  refine ⟨err b hb, err t ht, factor_two ?_, limits hb, limits ht⟩
  filter_upwards [h,ht] with n hn hn'
  exact ⟨sub_le_sub_left hn'.2.2.2 _, (row_bounds hn).2.2.1,
    sub_le_self _ (interval hn').1⟩

/-- The dominator in Row always exists. -/
theorem row_exists {n M : ℕ} {X : Type u} [ms : MeasurableSpace X]
    (E : Experiment X n M) :
    ∃ t : ℝ, Row.{u} n E.minimaxRisk E.mixtureConverse t := by
  have hM := E.M_ge_two
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let q := ENNReal.ofReal (M : ℝ)⁻¹
  let P := ∑ c : Fin M, q • (E.R c : Measure X)
  have hp : IsProbabilityMeasure P := by
    constructor
    simp only [P, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    unfold q
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (inv_pos.mpr hm).le)]
    simp [hm.ne']
  let μ : ProbabilityMeasure X := ⟨P,hp⟩
  refine ⟨_, X, ms, M, E, μ, ?_, rfl, rfl, rfl⟩
  intro c s hs
  change P s = 0 at hs
  unfold P at hs
  rw [sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)] at hs
  have ht := hs c (Finset.mem_univ _)
  rw [smul_apply, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm)).ne'

def thresholds (r t ε : ℝ) : Prop :=
  ((t ≤ 1 - Real.sqrt (1 - ε)) → r ≤ ε) ∧
  (r ≤ ε → t ≤ ε) ∧ (1 - ε ≤ t → 1 - ε ≤ r) ∧
  (1 - ε ≤ r → 1 - Real.sqrt ε ≤ t)

/-- Finite threshold tests hold for the full mixture and the power bound. -/
theorem row_finite {n : ℕ} {r b t ε : ℝ} (h : Row.{u} n r b t)
    (he : ε ∈ Set.Icc (0 : ℝ) 1) :
    thresholds r b ε ∧ thresholds r t ε :=
  ⟨finite (row_bounds h).1 he, finite (row_bounds h).2.1 he⟩

/-- A single replay target for the single-observation power comparison, including
existence at every experiment, the two finite tests, and both exponent pairs.
The computational cost problem is separate. -/
theorem comparison :
    (∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M),
      ∃ t : ℝ, Row.{u} n E.minimaxRisk E.mixtureConverse t) ∧
    (∀ {n : ℕ} {r b t : ℝ}, Row.{u} n r b t →
      Accurate r b ∧ Accurate r t ∧ 1 - t ≤ 2 * (1 - r) ∧
      1 - Real.sqrt (1 - b) ≤ t ∧ t ≤ 1 - (1 - b)^2 ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, thresholds r b ε ∧ thresholds r t ε) ∧
    (∀ {r b t : ℕ → ℝ}, (∀ᶠ n in atTop, Row.{u} n (r n) (b n) (t n)) →
    matching b r ∧ matching t r ∧ matching (fun n => 1 - r n) (fun n => 1 - t n) ∧
    ((Tendsto r atTop (𝓝 0) ↔ Tendsto b atTop (𝓝 0)) ∧
     (Tendsto r atTop (𝓝 1) ↔ Tendsto b atTop (𝓝 1))) ∧
    ((Tendsto r atTop (𝓝 0) ↔ Tendsto t atTop (𝓝 0)) ∧
     (Tendsto r atTop (𝓝 1) ↔ Tendsto t atTop (𝓝 1)))) := by
  refine ⟨fun E => row_exists E, ?_, fun h => tests h⟩
  intro n r b t h
  obtain ⟨a,c,d,e,f⟩ := row_bounds h
  exact ⟨a,c,d,e,f,fun _ he => row_finite h he⟩

end
end MinimaxTesting.Transfer
