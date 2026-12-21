import Statement
import Statement.RatePaths

/-! A single family realizes arbitrary cell values on both ceiling grids. -/

open Filter Topology
namespace MinimaxTesting.Realization
noncomputable section

/-- On each positive-rate path the comparison with n² eventually recovers
the regime. The starting index can depend on the rate. -/
private theorem grid_selector (e : Bool) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n in atTop, decide (n ^ 2 < size e γ n) = e := by
  cases e
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop γ)] with n hn
    have h : size false γ n ≤ n ^ 2 := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_pow, sq]
      exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
    simp [h.not_gt]
  · have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (Real.one_lt_exp_iff.mpr hγ)
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have h : n ^ 2 < size true γ n := by
      apply Nat.lt_ceil.mpr
      rw [Nat.cast_pow, Real.exp_natCast_mul]
      exact (div_lt_one (pow_pos (Real.exp_pos _) _)).mp hn
    simp [h]

/-- The two input tables can disagree at every cell. One family, fixed
before choosing the regime and rate, realizes both prescriptions eventually
on every positive-rate path, up to the random guessing factor. -/
theorem grid_inverse (u : Bool → ℕ → ℕ → ℝ)
    (hu : ∀ e n M, u e n M ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A : Family, ∀ e : Bool, ∀ γ : ℝ, 0 < γ →
      let m := size e γ
      (∀ᶠ n in atTop, risk A n (m n) = u e n (m n) * (1 - (m n : ℝ)⁻¹)) ∧
      ∀ a : ℝ, onPath (risk A) m a ↔ Tendsto (fun n => u e n (m n)) atTop (𝓝 a) := by
  let t (n M : ℕ) := u (decide (n ^ 2 < M)) n M
  let q (n M : ℕ) := t n M ^ ((n : ℝ)⁻¹)
  have hq (n M : ℕ) : q n M ∈ Set.Icc (0 : ℝ) 1 := by
    have ht : t n M ∈ Set.Icc (0 : ℝ) 1 := hu _ _ _
    exact ⟨Real.rpow_nonneg ht.1 _, Real.rpow_le_one ht.1 ht.2 (by positivity)⟩
  let A : Family := fun n M hn hM => reveal hn hM (q n M) (hq n M)
  refine ⟨A, fun e γ hγ => ?_⟩
  let m := size e γ
  have hm : Tendsto m atTop atTop := size_tendsto hγ e
  have hpath : (fun n => risk A n (m n)) =ᶠ[atTop]
      (fun n => u e n (m n) * (1 - (m n : ℝ)⁻¹)) := by
    filter_upwards [grid_selector e hγ, eventually_gt_atTop 0,
      hm.eventually (eventually_ge_atTop 2)] with n hs hn hM
    change decide (n ^ 2 < m n) = e at hs
    have ht : t n (m n) ∈ Set.Icc (0 : ℝ) 1 := hu _ _ _
    simp only [risk, dite_eq_left (And.intro hn hM), A, reveal_risk, q,
      Real.rpow_inv_natCast_pow ht.1 hn.ne']
    simp only [t, hs]
  refine ⟨hpath, fun a => ?_⟩
  have hf : Tendsto (fun n => 1 - (m n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm) :
        Tendsto (fun n => (m n : ℝ)⁻¹) atTop (𝓝 0))
  change Tendsto (fun n => risk A n (m n)) atTop (𝓝 a) ↔ _
  rw [tendsto_congr' hpath]
  constructor
  · intro ha
    have h := ha.div hf one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hm.eventually (eventually_ge_atTop 2)] with n hn
    have hM : 1 < (m n : ℝ) := by exact_mod_cast (show 1 < m n by omega)
    exact mul_div_cancel_right₀ _ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hM)).ne'
  · intro ha
    simpa only [mul_one] using ha.mul hf

end
end MinimaxTesting.Realization
