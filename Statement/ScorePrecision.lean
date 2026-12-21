import Statement
import Statement.FourierTests

/-! Transfer from a certified enclosure or a one-sided approximation.
No part of the proof assumes a method of computing the input enclosure. -/
open MeasureTheory Filter Topology
namespace MinimaxTesting.FourierTests
open Transfer
noncomputable section
universe u

def Approved (n M : ℕ) (r b y : ℝ) : Prop :=
  ∃ t, Cell.{u} n M r b t ∧ y ≤ t ∧ t - y ≤ r / (4 * M)

theorem margin {n M : ℕ} {r b y : ℝ} (h : Approved.{u} n M r b y) :
    Accurate r y ∧ 1 - y ≤ 3 * (1 - r) := by
  obtain ⟨t, ⟨X,ms,E,μ,hμ,rfl,rfl,rfl⟩,hyt,hd⟩ := h
  obtain ⟨_,hlo,hhi,hfactor,_⟩ := E.fourierConverse_bounds μ hμ
  have hm := E.M_ge_two
  have hr := E.minimaxRisk_mem
  have hm' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hf : (M : ℝ)⁻¹ ≤ 1 - E.minimaxRisk := le_sub_comm.mp (Realization.ceiling E)
  have hs : 1 - E.minimaxRisk ≤ Real.sqrt (1 - E.minimaxRisk) :=
    Real.le_sqrt_of_sq_le (by nlinarith [hr.1,hr.2])
  rw [div_mul_eq_div_div, div_eq_mul_inv _ (M : ℝ)] at hd
  have hu := mul_le_of_le_one_left (inv_nonneg.mpr hm'.le) hr.2
  have hv := mul_le_mul_of_nonneg_left (hf.trans hs) hr.1
  refine ⟨⟨hr.1,hr.2,?_, hyt.trans hhi⟩, ?_⟩ <;> nlinarith

/-- Error control without knowing the true risk. The point y is a nonnegative
lower endpoint of a certified score interval. -/
theorem enclosure_stop {n M : ℕ} {r b t z δ : ℝ} (h : Cell.{u} n M r b t)
    (herr : |z - t| ≤ δ) (hstop : 8 * (M : ℝ) * δ ≤ max 0 (z - δ)) :
    Approved.{u} n M r b (max 0 (z - δ)) := by
  have ha := (cell_tests h).2.1
  have ht := (interval ha).1
  have he := abs_le.mp herr
  have hlo : max 0 (z - δ) ≤ t := max_le ht (by linarith)
  refine ⟨t,h,hlo,?_⟩
  obtain ⟨X,ms,E,_,_⟩ := h
  have hm := E.M_ge_two
  have hm' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [le_div_iff₀ (by positivity)]
  have htop := hlo.trans ha.2.2.2
  have hh : t - max 0 (z - δ) ≤ 2 * δ := by linarith [le_max_right 0 (z-δ)]
  nlinarith [mul_le_mul_of_nonneg_right hh hm'.le]

theorem precision_limits {m : ℕ → ℕ} {r b y : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Approved.{u} n (m n) (r n) (b n) (y n)) :
    matching y r ∧ matching (fun n => 1 - r n) (fun n => 1 - y n) ∧
    (Tendsto r atTop (𝓝 0) ↔ Tendsto y atTop (𝓝 0)) ∧
    (Tendsto r atTop (𝓝 1) ↔ Tendsto y atTop (𝓝 1)) := by
  have ha := h.mono fun _ hi => (margin hi).1
  refine ⟨factor_two ?_, ?_, limits ha⟩
  · filter_upwards [ha] with n hn
    exact ⟨hn.2.2.2, by nlinarith [(interval hn).2.2.1,sq_nonneg (y n)], hn.2.1⟩
  · let z := fun n => min (2 * (1 - r n)) (1 - y n)
    have hm : matching (fun n => 1 - r n) z := by
      apply factor_two
      filter_upwards [ha] with n hn
      exact ⟨le_min (by linarith [hn.2.1]) (sub_le_sub_left hn.2.2.2 _),
        min_le_left _ _,(min_le_right _ _).trans (sub_le_self _ (interval hn).1)⟩
    have hm' : matching z (fun n => 1 - y n) := by
      apply factor_two
      filter_upwards [h] with n hn
      obtain ⟨ht,hf⟩ := margin hn
      refine ⟨min_le_right _ _,?_,sub_le_self _ (interval ht).1⟩
      unfold z
      rcases le_total (2*(1-r n)) (1-y n) with hl|hl
      · rw [min_eq_left hl]
        linarith [ht.2.1]
      · rw [min_eq_right hl]
        linarith [ht.2.1,ht.2.2.2]
    exact ⟨hm.1.trans hm'.1,hm.2.trans hm'.2⟩

end
end MinimaxTesting.FourierTests
