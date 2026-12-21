import Statement
import Statement.OrderFourier

/-! Exact finite sample tests including equality. Each order has the same
integral dimensions. The all-orders predicates need not be decidable by
a fixed finite number of oracle replies. -/
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace MinimaxTesting.Experiment
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}
variable (E : Experiment X n M) (μ : ProbabilityMeasure X)
    (hμ : ∀ i, (E.R i : Measure X) ≪ (μ : Measure X))

def orderFraction (k : ℕ) : ℝ := 1 - ((k:ℝ)+2)⁻¹

include hμ in
theorem order_bounds (k : ℕ) :
    orderFraction k * E.minimaxRisk ≤ E.orderConverse μ k ∧
    E.orderConverse μ k ≤ E.minimaxRisk ∧
    1 - E.orderConverse μ k ≤ (1 - E.minimaxRisk)^orderFraction k ∧
    1 - E.orderConverse μ k ≤ (M:ℝ)^((k:ℝ)+2)⁻¹ * (1 - E.minimaxRisk) := by
  rw [E.orderConverse_eq μ]
  have hp : 1 < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hf : 0 < orderFraction k := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have ht := E.powerConverse_bounds μ hμ hp.le
  refine ⟨?_,ht⟩
  have hg := Real.geom_mean_le_arith_mean2_weighted hf.le
    (inv_nonneg.mpr (zero_le_one.trans hp.le)) (sub_nonneg.mpr E.minimaxRisk_mem.2)
    (zero_le_one : (0 : ℝ) ≤ 1) (sub_add_cancel _ _)
  rw [Real.one_rpow, mul_one] at hg
  unfold orderFraction at *
  linarith [ht.2.1]

theorem order_fraction_limit : Tendsto orderFraction atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => ((k:ℝ)+2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  change Tendsto (fun k : ℕ => 1 - ((k:ℝ)+2)⁻¹) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h

include hμ in
theorem order_tests :
    (∀ k, orderFraction k * E.minimaxRisk ≤ E.orderConverse μ k ∧
      E.orderConverse μ k ≤ E.minimaxRisk ∧
      1 - E.orderConverse μ k ≤ (1 - E.minimaxRisk)^orderFraction k ∧
      1 - E.orderConverse μ k ≤ (M:ℝ)^((k:ℝ)+2)⁻¹ * (1-E.minimaxRisk)) ∧
    Tendsto (E.orderConverse μ) atTop (𝓝 E.minimaxRisk) ∧
    (⨆ k, E.orderConverse μ k) = E.minimaxRisk ∧
    ∀ ε : ℝ, (E.minimaxRisk ≤ ε ↔ ∀ k, E.orderConverse μ k ≤ ε) ∧
      (1-ε ≤ E.minimaxRisk ↔ ∀ k, orderFraction k * (1-ε) ≤ E.orderConverse μ k) := by
  have hb := E.order_bounds μ hμ
  have ha (x : ℝ) : Tendsto (fun k => orderFraction k * x) atTop (𝓝 x) := by
    simpa only [one_mul] using order_fraction_limit.mul_const x
  have ht : Tendsto (E.orderConverse μ) atTop (𝓝 E.minimaxRisk) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (ha _) tendsto_const_nhds
      (fun k => (hb k).1) (fun k => (hb k).2.1)
  have hu : BddAbove (Set.range (E.orderConverse μ)) := by
    refine ⟨E.minimaxRisk,?_⟩
    rintro _ ⟨k,rfl⟩
    exact (hb k).2.1
  refine ⟨hb,ht, le_antisymm (ciSup_le fun k => (hb k).2.1)
    (le_of_tendsto ht (.of_forall fun k => le_ciSup hu k)), fun ε => ?_⟩
  refine ⟨⟨fun he k => (hb k).2.1.trans he,fun he => le_of_tendsto ht (.of_forall he)⟩,
    fun he k => ?_,fun he => le_of_tendsto (ha _) (.of_forall fun k => (he k).trans (hb k).2.1)⟩
  have hf : 0 ≤ orderFraction k := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  exact (mul_le_mul_of_nonneg_left he hf).trans (hb k).1

end
end MinimaxTesting.Experiment
