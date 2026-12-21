import Statement
import Statement.PilotScreen

/-! The pilot can report zero on quiet cells without changing any
asymptotic test, despite losing the finite lower comparison there. -/
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace MinimaxTesting.Pilot
open Transfer FourierTests Realization
noncomputable section
universe u

theorem screened_path {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {r b y : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Screened.{u} n (m n) (r n) (b n) (y n)) :
    Tests r b y := by
  classical
  let p := fun n (x : ℝ) => Approved.{u} n (m n) (r n) (b n) x ∧
    (y n = x ∨ y n = 0 ∧ r n ≤ tiny n)
  let x := fun n => if h : ∃ z, p n z then h.choose else 0
  have hx : ∀ᶠ n in atTop, p n (x n) := by
    filter_upwards [h] with n hn
    have he : ∃ z, p n z := hn
    simp only [x,dite_eq_left he]
    exact he.choose_spec
  have ha := hx.mono fun _ hi => hi.1
  have ht := AllCells.path hm ha
  have hs : ∀ᶠ n in atTop, y n = x n ∨ y n = 0 ∧ x n ≤ tiny n := by
    filter_upwards [hx] with n hn
    exact hn.2.imp_right (fun hh => ⟨hh.1,(margin hn.1).1.2.2.2.trans hh.2⟩)
  have he := small_matching hs
  have hu : matching (fun n => 1 - x n) (fun n => 1 - y n) := by
    apply factor_two
    filter_upwards [hs,ha,eventually_gt_atTop 0] with n hn hv hp
    have hx := interval (margin hv).1
    rcases hn with hn|⟨hn,hb⟩
    · rw [hn]
      exact ⟨le_rfl,by linarith [hx.2.1,hx.2.2.2],by linarith [hx.1]⟩
    · rw [hn]
      exact ⟨by linarith [hx.1],by linarith [tiny_le n hp],by linarith⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ht
  refine ⟨h₁,⟨he.1.trans h₂.1,he.2.trans h₂.2⟩,⟨h₃.1.trans hu.1,h₃.2.trans hu.2⟩,
    h₄,h₅,fun a => (h₆ a).trans ?_⟩
  have hd : Tendsto (fun n => x n - y n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' tiny_limit ?_ ?_
    · filter_upwards [hs,ha] with n hn hv
      rcases hn with hn|⟨hn,_⟩ <;> rw [hn] <;> linarith [(interval (margin hv).1).1]
    · filter_upwards [hs] with n hn
      rcases hn with hn|⟨hn,hb⟩
      · rw [hn,sub_self]; unfold tiny; positivity
      · rwa [hn,sub_zero]
  constructor
  · intro hv
    simpa [Pi.sub_def] using hv.sub hd
  · intro hv
    simpa [Pi.add_def] using hd.add hv

theorem screened_grids {r b y : ℕ → ℕ → ℝ}
    (h : ∀ᶠ n in atTop, ∀ M ≥ 2, Screened.{u} n M (r n M) (b n M) (y n M)) :
    AllCells.BothGrids r b y := by
  intro γ hγ e m
  have hm : Tendsto m atTop atTop := size_tendsto hγ e
  apply screened_path.{u} hm
  filter_upwards [h, hm.eventually (eventually_ge_atTop 2)] with n hn hmn
  exact hn _ hmn

end
end MinimaxTesting.Pilot
