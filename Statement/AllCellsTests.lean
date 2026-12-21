import Statement
import Statement.AllCells
import Statement.ScorePrecision

/-!
On the simultaneous success event, approved approximate Fourier outputs give
finite tests at every cell. All asymptotic tests hold almost surely, for all
positive real rates at once. The per-cell probability estimate is an input.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
namespace MinimaxTesting.AllCells
open Transfer Realization FourierTests
noncomputable section
universe u v

/-- Allow the full downward error permitted by Approved. -/
def coefficient (M : ℕ) : ℝ := fraction M - 1 / (4 * M : ℝ)

private theorem coefficient_pos {M : ℕ} (hm : 2 ≤ M) : 0 < coefficient M := by
  have hM : (2 : ℝ) ≤ M := by exact_mod_cast hm
  have h₁ : ((M:ℝ) + 2)⁻¹ ≤ (1:ℝ) / 4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h₂ : 1 / (4 * M : ℝ) ≤ (1:ℝ) / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold coefficient fraction
  linarith

/-- The score is accurate, comparable with the optimized mixture in both
directions, and close in relative terms to both risk and success. -/
def Bounds (M : ℕ) (r b y : ℝ) : Prop :=
  Accurate r y ∧ Accurate r b ∧
  1 - Real.sqrt (1 - b) ≤ y ∧ y ≤ 1 - (1 - b)^2 ∧
  coefficient M * r ≤ y ∧ 1 - y ≤ (9/4) * (1 - r) ∧
  ∀ ε ∈ Set.Icc (0 : ℝ) 1, thresholds r b ε ∧ thresholds r y ε

theorem bounds {n M : ℕ} {r b y : ℝ} (h : Approved.{u} n M r b y) :
    Bounds M r b y := by
  have hy := (margin h).1
  obtain ⟨t,hc,_,hd⟩ := h
  obtain ⟨_,hb,hs,_,_,hf,_⟩ := (cell_tests hc).2
  refine ⟨hy,hb,?_,hy.2.2.2.trans (interval hb).2.2.1,?_,?_,fun _ he =>
    ⟨finite hb he,finite hy he⟩⟩
  · exact (sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left hb.2.2.2 _)) _).trans hy.2.2.1
  · rw [coefficient, sub_mul, one_div, inv_mul_eq_div]
    linarith
  · have hl : (M:ℝ)⁻¹ ≤ 1 - r := by
      obtain ⟨X,ms,E,μ,_,rfl,_⟩ := hc
      exact le_sub_comm.mp (Realization.ceiling E)
    have h' := mul_le_of_le_one_left (show 0 ≤ (M:ℝ)⁻¹ by positivity) hy.2.1
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (M : ℝ)] at hd
    linarith

/-- Necessary and sufficient tests are given separately, for individual
sample sizes as well as all later valid sample sizes. -/
def Samples (m : ℕ → ℕ) (r y : ℕ → ℝ) (ε : ℝ) : Prop :=
  enclosure m (sizes m fun n => y n ≤ coefficient (m n) * ε)
    (sizes m fun n => r n ≤ ε) (sizes m fun n => y n ≤ ε) ∧
  enclosure m (sizes m fun n => 1 - ε ≤ y n)
    (sizes m fun n => 1 - ε ≤ r n)
    (sizes m fun n => max (coefficient (m n) * (1 - ε)) (1 - (9/4) * ε) ≤ y n)

theorem samples {m : ℕ → ℕ} {r b y : ℕ → ℝ}
    (h : ∀ n, valid m n → Bounds (m n) (r n) (b n) (y n)) (ε : ℝ) :
    Samples m r y ε := by
  refine ⟨enclose ?_ ?_,enclose ?_ ?_⟩
  · intro n hn
    exact ⟨hn.1,le_of_mul_le_mul_left ((h n hn.1).2.2.2.2.1.trans hn.2)
      (coefficient_pos hn.1.2)⟩
  · intro n hn
    exact ⟨hn.1,(h n hn.1).1.2.2.2.trans hn.2⟩
  · intro n hn
    exact ⟨hn.1,hn.2.trans (h n hn.1).1.2.2.2⟩
  · intro n hn
    obtain ⟨_,_,_,_,hf,hs,_⟩ := h n hn.1
    exact ⟨hn.1,max_le ((mul_le_mul_of_nonneg_left hn.2
      (coefficient_pos hn.1.2).le).trans hf) (by linarith [hn.2])⟩

/-- For growing label counts, the relative error in risk tends to zero.
The limit comparison holds at every real value, including both endpoints. -/
theorem path {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {r b y : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Approved.{u} n (m n) (r n) (b n) (y n)) :
    Tests r b y := by
  have hb := h.mono fun _ hi => (bounds hi).2.1
  have herr := precision_limits h
  refine ⟨factor_two ?_,herr.1,herr.2.1,(limits hb).1,(limits hb).2,?_⟩
  · filter_upwards [hb] with n hn
    exact ⟨hn.2.2.2, by nlinarith [(interval hn).2.2.1,sq_nonneg (b n)], hn.2.1⟩
  have ht : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have h₁ : Tendsto (fun n => ((m n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ ht)
  have h₂ : Tendsto (fun n => 1 / (4 * m n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ht.const_mul_atTop (by norm_num))
  have he : Tendsto (fun n => r n - y n) atTop (𝓝 0) := by
    have hd := h₁.add h₂
    rw [zero_add] at hd
    refine tendsto_const_nhds.squeeze' hd ?_ ?_
    · exact h.mono fun _ hi => sub_nonneg.mpr (margin hi).1.2.2.2
    · filter_upwards [h] with n hn
      obtain ⟨hy,_,_,_,hf,_⟩ := bounds hn
      unfold coefficient fraction at hf
      have hi : 0 ≤ ((m n : ℝ) + 2)⁻¹ + 1 / (4 * m n : ℝ) := by positivity
      nlinarith [mul_le_of_le_one_right hi hy.2.1]
  intro a
  constructor
  · intro hr
    simpa [Pi.sub_def] using hr.sub he
  · intro hy
    simpa [Pi.add_def] using he.add hy

def BothGrids (r b y : ℕ → ℕ → ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ e : Bool,
    let m := size e γ
    Tests (curve r m) (curve b m) (curve y m)

theorem both_grids {r b y : ℕ → ℕ → ℝ}
    (h : ∀ᶠ n in atTop, ∀ M ≥ 2, Approved.{u} n M (r n M) (b n M) (y n M)) :
    BothGrids r b y := by
  intro γ hγ e m
  have hm : Tendsto m atTop atTop := size_tendsto hγ e
  apply path.{u} hm
  filter_upwards [h, hm.eventually (eventually_ge_atTop 2)] with n hn hmn
  exact hn _ hmn

/-- A single joint replay target. The failure sets and outputs are on a
given probability space. No cross-cell independence or measurability of
the outputs is required. Failure probabilities are outer probabilities. -/
def Guarantees : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ} {F : ℕ → ℕ → Set Ω}, 0 < L →
    (∀ n M, 0 < n → 2 ≤ M → P.real (F n M) ≤ 2 / (budget L n M : ℝ)) →
    (∀ n M, 0 < n → 2 ≤ M → 0 < budget L n M) ∧
    (∀ d e : ℕ, 0 < d → 2 ≤ e →
      P.real {ω | ∃ n ≥ d, ∃ M ≥ e, ω ∈ F n M} ≤ 1 / L / e / d) ∧
    (∃ G : Set Ω, MeasurableSet G ∧ 1 - 1 / (2 * (L : ℝ)) ≤ P.real G ∧
      ∀ ω ∈ G, ∀ n M, 0 < n → 2 ≤ M → ω ∉ F n M) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ M ≥ 2, ω ∉ F n M) ∧
    ∀ (r b : ℕ → ℕ → ℝ) (y : Ω → ℕ → ℕ → ℝ),
      (∀ n M, 0 < n → 2 ≤ M → ∀ ω ∉ F n M,
        Approved.{u} n M (r n M) (b n M) (y ω n M)) →
      (∃ G : Set Ω, MeasurableSet G ∧ 1 - 1 / (2 * (L : ℝ)) ≤ P.real G ∧
        ∀ ω ∈ G,
          (∀ n M, 0 < n → 2 ≤ M → ω ∉ F n M ∧ Bounds M (r n M) (b n M) (y ω n M)) ∧
          (∀ (m : ℕ → ℕ) (ε : ℝ), Samples m (curve r m) (curve (y ω) m) ε) ∧
          BothGrids r b (y ω)) ∧
      (∀ᵐ ω ∂P, BothGrids r b (y ω))

theorem guarantees : Guarantees.{u,v} := by
  intro Ω ms P hp L F hL h
  obtain ⟨hk,ht,hg,ha⟩ := confidence hL h
  refine ⟨hk,ht,hg,ha,?_⟩
  intro r b y hy
  have hgrids (ω : Ω) (hw : ∀ᶠ n in atTop, ∀ M ≥ 2, ω ∉ F n M) :
      BothGrids r b (y ω) := by
    apply both_grids.{u}
    filter_upwards [eventually_gt_atTop 0,hw] with n hn hω
    exact fun M hM => hy n M hn hM ω (hω M hM)
  obtain ⟨G,hm,hpG,hw⟩ := hg
  refine ⟨⟨G,hm,hpG,?_⟩,ha.mono hgrids⟩
  intro ω hω
  have hv (n M : ℕ) (hn : 0 < n) (hM : 2 ≤ M) :=
    bounds (hy n M hn hM ω (hw ω hω n M hn hM))
  refine ⟨fun n M hn hM => ⟨hw ω hω n M hn hM,hv n M hn hM⟩,
    fun m => samples (b := curve b m) (fun n hn => hv n _ hn.1 hn.2),hgrids ω ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact fun M hM => hw ω hω n M hn hM

end
end MinimaxTesting.AllCells
