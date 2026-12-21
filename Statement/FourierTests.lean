import Statement
import Statement.PowerFourierTransform
import Statement.Exponents
import Statement.RatePaths

/-!
A finite-dimensional expression with single-observation law access. No assumption
on evaluation complexity enters these mathematical comparisons.
-/

open MeasureTheory Filter Topology
namespace MinimaxTesting.FourierTests
open Transfer Realization
noncomputable section
universe u

/-- A common dominating law can always be formed at the level of one observation. -/
theorem dominates {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M) :
    ∃ μ : ProbabilityMeasure X, ∀ i, (E.R i : Measure X) ≪ (μ : Measure X) := by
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
  refine ⟨⟨P,hp⟩, ?_⟩
  intro c s hs
  change P s = 0 at hs
  unfold P at hs
  rw [sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)] at hs
  have ht := hs c (Finset.mem_univ _)
  rw [smul_apply, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm)).ne'

def Cell (n M : ℕ) (r b t : ℝ) : Prop :=
  ∃ (X : Type u) (_ : MeasurableSpace X) (E : Experiment X n M) (μ : ProbabilityMeasure X),
    (∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) ∧
    r = E.minimaxRisk ∧ b = E.mixtureConverse ∧ t = E.fourierConverse μ

def fraction (M : ℕ) : ℝ := 1 - ((M : ℝ) + 2)⁻¹

def FiniteTests (M : ℕ) (r b t : ℝ) : Prop :=
  Accurate r t ∧ Accurate r b ∧ 1 - t ≤ 2 * (1 - r) ∧
  1 - Real.sqrt (1 - b) ≤ t ∧ t ≤ 1 - (1 - b)^2 ∧
  fraction M * r ≤ t ∧
  ∀ ε ∈ Set.Icc (0 : ℝ) 1, thresholds r b ε ∧ thresholds r t ε ∧
    (t ≤ fraction M * ε → r ≤ ε) ∧
    (1 - ε ≤ r → max (fraction M * (1 - ε)) (1 - 2*ε) ≤ t)

theorem cell_tests {n M : ℕ} {r b t : ℝ} (h : Cell.{u} n M r b t) :
    Row.{u} n r b t ∧ FiniteTests M r b t := by
  obtain ⟨X,ms,E,μ,hμ,rfl,rfl,rfl⟩ := h
  have hrow : Row.{u} n E.minimaxRisk E.mixtureConverse (E.fourierConverse μ) :=
    ⟨X,ms,M,E,μ,hμ,rfl,rfl,(E.fourierConverse_eq μ).trans (E.transformedConverse_eq μ).symm⟩
  obtain ⟨hb,ht,hs,hbt,htb⟩ := row_bounds hrow
  have hp : 1 < (M : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hf : 0 < fraction M := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have hsharp : fraction M * E.minimaxRisk ≤ E.fourierConverse μ := by
    have hpow := (E.powerConverse_bounds μ hμ hp.le).2.1
    have hg := Real.geom_mean_le_arith_mean2_weighted hf.le
      (inv_nonneg.mpr (zero_le_one.trans hp.le)) (sub_nonneg.mpr ht.2.1)
      (zero_le_one : (0 : ℝ) ≤ 1) (sub_add_cancel _ _)
    rw [Real.one_rpow, mul_one] at hg
    unfold fraction at *
    rw [E.fourierConverse_eq μ]
    nlinarith
  refine ⟨hrow, ht, hb, hs, hbt, htb, hsharp, fun ε hε =>
    ⟨finite hb hε, finite ht hε, fun he => ?_, fun he => ?_⟩⟩
  · exact le_of_mul_le_mul_left (hsharp.trans he) hf
  · exact max_le ((mul_le_mul_of_nonneg_left he hf.le).trans hsharp) (by linarith)

def Tests (r b t : ℕ → ℝ) : Prop :=
  matching b r ∧ matching t r ∧ matching (fun n => 1 - r n) (fun n => 1 - t n) ∧
  (Tendsto r atTop (𝓝 0) ↔ Tendsto b atTop (𝓝 0)) ∧
  (Tendsto r atTop (𝓝 1) ↔ Tendsto b atTop (𝓝 1)) ∧
  (∀ a : ℝ, Tendsto r atTop (𝓝 a) ↔ Tendsto t atTop (𝓝 a))

theorem all_limits {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {r b t : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Cell.{u} n (m n) (r n) (b n) (t n)) : Tests r b t := by
  obtain ⟨hmix,herr,hsuc,⟨h0,h1⟩,_⟩ := tests (h.mono fun _ hi => (cell_tests hi).1)
  refine ⟨hmix,herr,hsuc,h0,h1,?_⟩
  let d := fun n => ((m n : ℝ) + 2)⁻¹
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hm))
  have he : Tendsto (fun n => r n - t n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hd ?_ ?_
    · exact h.mono fun _ hi => sub_nonneg.mpr (cell_tests hi).2.1.2.2.2
    · filter_upwards [h] with n hn
      obtain ⟨ht,_,_,_,_,hf,_⟩ := (cell_tests hn).2
      unfold fraction at hf
      unfold d
      have hi : 0 ≤ ((m n : ℝ) + 2)⁻¹ := by positivity
      nlinarith [mul_le_of_le_one_right hi ht.2.1]
  intro a
  constructor
  · intro hr
    simpa [Pi.sub_def] using hr.sub he
  · intro ht
    simpa [Pi.add_def] using he.add ht

def curve (v : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (n : ℕ) := v n (m n)
def valid (m : ℕ → ℕ) (n : ℕ) := 0 < n ∧ 2 ≤ m n
def sizes (m : ℕ → ℕ) (P : ℕ → Prop) := {n | valid m n ∧ P n}

/-- A tail can include invalid early indices. -/
def permanent (m : ℕ → ℕ) (A : Set ℕ) :=
  {n | valid m n ∧ ∀ j ≥ n, valid m j → j ∈ A}

def enclosure (m : ℕ → ℕ) (L A U : Set ℕ) : Prop :=
  L ⊆ A ∧ A ⊆ U ∧ permanent m L ⊆ permanent m A ∧ permanent m A ⊆ permanent m U

theorem enclose {m : ℕ → ℕ} {L A U : Set ℕ} (hl : L ⊆ A) (hu : A ⊆ U) :
    enclosure m L A U :=
  ⟨hl,hu,fun _ h => ⟨h.1, fun j hj hv => hl (h.2 j hj hv)⟩,
    fun _ h => ⟨h.1, fun j hj hv => hu (h.2 j hj hv)⟩⟩

def sampleTests (m : ℕ → ℕ) (r t : ℕ → ℝ) (ε : ℝ) : Prop :=
  enclosure m (sizes m fun n => t n ≤ fraction (m n) * ε)
    (sizes m fun n => r n ≤ ε) (sizes m fun n => t n ≤ ε) ∧
  enclosure m (sizes m fun n => 1 - ε ≤ t n)
    (sizes m fun n => 1 - ε ≤ r n)
    (sizes m fun n => max (fraction (m n) * (1 - ε)) (1 - 2*ε) ≤ t n)

theorem sample_sets {m : ℕ → ℕ} {r b t : ℕ → ℝ}
    (h : ∀ n, valid m n → Cell.{u} n (m n) (r n) (b n) (t n))
    {ε : ℝ} (he : ε ∈ Set.Icc (0 : ℝ) 1) : sampleTests m r t ε := by
  have hv (n) (hn : valid m n) := (cell_tests (h n hn)).2.2.2.2.2.2.2 ε he
  exact ⟨enclose (fun n hn => ⟨hn.1,(hv n hn.1).2.2.1 hn.2⟩)
          (fun n hn => ⟨hn.1,(hv n hn.1).2.1.2.1 hn.2⟩),
         enclose (fun n hn => ⟨hn.1,(hv n hn.1).2.1.2.2.1 hn.2⟩)
          (fun n hn => ⟨hn.1,(hv n hn.1).2.2.2 hn.2⟩)⟩

theorem fourier_tests :
    (∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M),
      (∃ μ : ProbabilityMeasure X, ∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) ∧
      ∀ μ : ProbabilityMeasure X, (∀ i, (E.R i : Measure X) ≪ (μ : Measure X)) →
        FiniteTests M E.minimaxRisk E.mixtureConverse (E.fourierConverse μ)) ∧
    (∀ {m : ℕ → ℕ} {r b t : ℕ → ℝ},
      (∀ n, valid m n → Cell.{u} n (m n) (r n) (b n) (t n)) →
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, sampleTests m r t ε) ∧
    (∀ {r b t : ℕ → ℕ → ℝ},
      (∀ n M, 0 < n → 2 ≤ M → Cell.{u} n M (r n M) (b n M) (t n M)) →
      ∀ γ : ℝ, 0 < γ → ∀ e : Bool,
        let m := size e γ
        Tests (curve r m) (curve b m) (curve t m)) := by
  refine ⟨?_,fun h _ he => sample_sets h he, ?_⟩
  · intro n M X ms E
    exact ⟨dominates E, fun μ hμ =>
      (cell_tests (n := n) ⟨X,ms,E,μ,hμ,rfl,rfl,rfl⟩).2⟩
  · intro r b t h γ hγ e m
    have hm : Tendsto m atTop atTop := size_tendsto hγ e
    apply all_limits hm
    filter_upwards [eventually_gt_atTop 0, hm.eventually (eventually_ge_atTop 2)] with n hn hmn
    exact h n (m n) hn hmn

end
end MinimaxTesting.FourierTests
