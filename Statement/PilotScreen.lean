import Statement
import Statement.PilotDecay
import Statement.SamplingBits
import Statement.Certificate

/-! A fixed budget for screening the one-draw pair overlaps. -/
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace MinimaxTesting.Pilot
open Transfer FourierTests
noncomputable section
universe u

def bits (n M s : ℕ) := Prefix.width (4*M) + (n^2 + s)
def radius (n M s : ℕ) : ℝ := (1/2:ℝ)^(bits n M s)

theorem radius_bound (n M s : ℕ) :
    (4*M:ℝ) * radius n M s ≤ tiny n * (1/2:ℝ)^s := by
  have h := Prefix.scale_bits (Prefix.width_bounds (4*M)).1 (n^2+s)
  push_cast at h
  rw [pow_add (1/2:ℝ) (n^2)] at h
  exact h

theorem tiny_le (n : ℕ) (hn : 0 < n) : tiny n ≤ 1/2 := by
  simpa only [tiny,pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show 1 ≤ n^2 by exact Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem tiny_limit : Tendsto tiny atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_const_nhds.squeeze' ht (.of_forall fun n => by unfold tiny; positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith : n ≤ n^2)

variable {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M)

def quiet {n : ℕ} (s : ℕ) (a : Fin M → Fin M → ℝ) :=
  ∀ i j, i ≠ j → a i j ≤ 2 * radius n M s

def Screened (n M : ℕ) (r b y : ℝ) : Prop :=
  ∃ x, Approved.{u} n M r b x ∧ (y = x ∨ y = 0 ∧ r ≤ tiny n)

theorem screen (s : ℕ) (a : Fin M → Fin M → ℝ)
    (ha : ∀ i j, i ≠ j → |a i j - E.letterOverlap E.meanLaw i j| ≤ radius n M s) :
    (∀ i j, i ≠ j → 2 * radius n M s < a i j →
      (1/2:ℝ)^bits n M s ≤ E.letterOverlap E.meanLaw i j) ∧
    (quiet (n := n) s a →
      E.minimaxRisk < tiny n * (1/2:ℝ)^s ∧
      Screened.{u} n M E.minimaxRisk E.mixtureConverse 0 ∧
      (∀ ε : ℝ, (1/2:ℝ)^s ≤ ε → (1/2:ℝ)^s ≤ 1-ε →
        E.minimaxRisk ≤ ε ∧ ¬1-ε ≤ E.minimaxRisk)) := by
  constructor
  · intro i j hij h
    change radius n M s ≤ _
    linarith [(abs_le.mp (ha i j hij)).2]
  intro he
  obtain ⟨i,j,hij,hr⟩ := E.large_letterOverlap E.meanLaw E.meanLaw_spec.1
  have hm : (2:ℝ) ≤ M := by exact_mod_cast E.M_ge_two
  have hd : E.letterOverlap E.meanLaw i j ≤ 3 * radius n M s := by
    linarith [(abs_le.mp (ha i j hij)).1,he i j hij]
  have hp : 0 < radius n M s := by unfold radius; positivity
  have hl : E.minimaxRisk < tiny n * (1/2:ℝ)^s := by
    apply lt_of_lt_of_le _ (radius_bound n M s)
    refine hr.trans_lt ((mul_le_mul_of_nonneg_left hd (by linarith)).trans_lt ?_)
    nlinarith
  have ht := tiny_le n E.n_pos
  have hu : E.minimaxRisk < (1/2:ℝ)^s :=
    hl.trans_le (mul_le_of_le_one_left (by positivity) (by linarith))
  refine ⟨hl,⟨E.fourierConverse E.meanLaw,?_,Or.inr ⟨rfl,?_⟩⟩,
    fun ε h₁ h₂ => ⟨hu.le.trans h₁,(hu.trans_le h₂).not_ge⟩⟩
  · exact ⟨_,⟨X,inferInstance,E,E.meanLaw,E.meanLaw_spec.1,rfl,rfl,rfl⟩,le_rfl,
      by rw [sub_self]; exact div_nonneg E.minimaxRisk_mem.1 (by positivity)⟩
  · exact hl.le.trans (mul_le_of_le_one_right (by unfold tiny; positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))

end
end MinimaxTesting.Pilot
