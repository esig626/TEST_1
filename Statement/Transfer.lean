import Statement
import Statement.Imports.LinearArithmetic

/-!
Transfer of the finite accuracy guarantee. These are implications about two real
quantities. They do not assume or prove the frozen mixture theorem.
-/
open Filter Topology
namespace MinimaxTesting.Transfer

/-- The comparison available from test 1, with a risk in the unit interval. -/
def Accurate (r b : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ 1 - Real.sqrt (1 - r) ≤ b ∧ b ≤ r

theorem interval {r b : ℝ} (h : Accurate r b) :
    0 ≤ b ∧ b ≤ r ∧ r ≤ 1 - (1 - b)^2 ∧ r ≤ 1 := by
  obtain ⟨hr,hr',hl,hu⟩ := h
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hr')
  have hroot : Real.sqrt (1 - r) ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]
    linarith
  have ha : 1 - b ≤ Real.sqrt (1 - r) := by linarith
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - b) ha 2
  exact ⟨by linarith, hu, by linarith, hr'⟩

/-- Every risk in the recovered interval is compatible with the comparison. -/
theorem interval_iff (r b : ℝ) :
    Accurate r b ↔ 0 ≤ b ∧ b ≤ r ∧ r ≤ 1 - (1 - b)^2 := by
  constructor
  · intro h
    obtain ⟨h₁,h₂,h₃,_⟩ := interval h
    exact ⟨h₁,h₂,h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩
    have h₄ := Real.le_sqrt_of_sq_le (show (1-b)^2 ≤ 1-r by linarith)
    exact ⟨h₁.trans h₂, by linarith [sq_nonneg (1-b)], by linarith, h₂⟩

/-- Sufficient and necessary tests, separately for both targets, with endpoints. -/
theorem finite {r b ε : ℝ} (h : Accurate r b) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ((b ≤ 1 - Real.sqrt (1 - ε)) → r ≤ ε) ∧
    (r ≤ ε → b ≤ ε) ∧
    (1 - ε ≤ b → 1 - ε ≤ r) ∧
    (1 - ε ≤ r → 1 - Real.sqrt ε ≤ b) := by
  obtain ⟨_,hbr,hu,hr⟩ := interval h
  refine ⟨?_, fun he => hbr.trans he, fun he => he.trans hbr, ?_⟩
  · intro hb
    have h₁ : Real.sqrt (1 - ε) ≤ 1 - b := by linarith
    have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2
    rw [Real.sq_sqrt (sub_nonneg.mpr hε.2)] at h₂
    linarith
  · intro he
    have h₁ := Real.le_sqrt_of_sq_le (show (1 - b)^2 ≤ ε by linarith)
    linarith

/-- Eventual comparison suffices. In particular invalid early sample sizes are immaterial. -/
theorem limits {ι : Type*} {l : Filter ι} {r b : ι → ℝ}
    (h : ∀ᶠ i in l, Accurate (r i) (b i)) :
    (Tendsto r l (𝓝 0) ↔ Tendsto b l (𝓝 0)) ∧
    (Tendsto r l (𝓝 1) ↔ Tendsto b l (𝓝 1)) := by
  have hbr : ∀ᶠ i in l, b i ≤ r i := h.mono fun _ hi => hi.2.2.2
  constructor
  · constructor
    · intro hr
      exact tendsto_const_nhds.squeeze' hr (h.mono fun _ hi => (interval hi).1) hbr
    · intro hb
      have h2 : Tendsto (fun i => 2 * b i) l (𝓝 0) := by
        simpa using hb.const_mul (2 : ℝ)
      refine tendsto_const_nhds.squeeze' h2 (h.mono fun _ hi => hi.1) ?_
      filter_upwards [h] with i hi
      nlinarith [(interval hi).2.2.1, sq_nonneg (b i)]
  · constructor
    · intro hr
      have h1 : Tendsto (fun i => 1 - Real.sqrt (1 - r i)) l (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hr).sqrt)
      exact h1.squeeze' hr (h.mono fun _ hi => hi.2.2.1) hbr
    · intro hb
      exact hb.squeeze' tendsto_const_nhds hbr (h.mono fun _ hi => hi.2.1)

end MinimaxTesting.Transfer
