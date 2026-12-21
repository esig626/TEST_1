import Statement
import Statement.JointDecision

/-! Keep the completion and direct accuracy events before projecting to
the weaker asymptotic comparison. All grids use one fixed array. -/
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical
namespace MinimaxTesting.Joint
open AllCells Pilot FourierTests Realization
noncomputable section
universe u

def JointGrid : Prop :=
  IsProbabilityMeasure uniform ∧
  ∀ w : ℕ → ℕ → Law, ∃ g : ∀ n M, ℝ → Fin (w n M).count,
    (∀ n M, Measurable (g n M) ∧ ∀ D : Finset (Fin (w n M).count),
      uniform.real {x | g n M x ∈ D} = ∑ i ∈ D, (MW.start (w n M).pos).val i) ∧
    ∀ (L : ℕ) (Q : ℕ → ℕ → ℕ) (r b T : ℕ → ℕ → ℝ) (soft : ℕ → ℕ → Prop), 0 < L →
      (∀ n M, 0 < n → 2 ≤ M →
        Certified.{u} L n M (Q n M) (r n M) (b n M) (T n M) (soft n M) (w n M)) →
      let o := fun (x : ℝ) n M => (w n M).issue (g n M x)
      let y := fun (x : ℝ) n M => read (o x n M)
      let valid := fun x n M => Sound.{u} n M (Q n M) (r n M) (b n M) (T n M)
        (soft n M) (o x n M)
      (∀ n M, Measurable fun x => y x n M) ∧
      (∃ G : Set ℝ, MeasurableSet G ∧ 1 - 1 / (2 * (L:ℝ)) ≤ uniform.real G ∧
        ∀ x ∈ G, (∀ n M, 0 < n → 2 ≤ M → valid x n M) ∧
          BothGrids r b (y x) ∧
          ∀ m : ℕ → ℕ, (∀ n, FourierTests.valid m n → ¬soft n (m n)) →
            ∀ ε : ℝ, Samples m (curve r m) (curve (y x) m) ε) ∧
      (∀ᵐ x ∂uniform, (∀ᶠ n in atTop, ∀ M ≥ 2, valid x n M) ∧ BothGrids r b (y x))

theorem joint_grid : JointGrid.{u} := by
  refine ⟨uniform_probability,?_⟩
  intro w
  choose g hg using fun n M => realize (MW.start (w n M).pos)
  refine ⟨g,hg,?_⟩
  intro L Q r b T soft hl hv o y valid
  let F := fun n M => {x | ¬valid x n M}
  have hp (n M : ℕ) (hn : 0 < n) (hm : 2 ≤ M) :
      uniform.real (F n M) ≤ 2 / (budget L n M:ℝ) := by
    obtain ⟨D,hD,hs⟩ := hv n M hn hm
    refine le_trans (measureReal_mono ?_) (((hg n M).2 D).trans_le hD)
    exact fun x hx => by_contra fun h => hx (hs _ h)
  obtain ⟨_,_,⟨G,hG,hpG,hgG⟩,ha⟩ := confidence hl hp
  have hc (x : ℝ) (hx : ∀ᶠ n in atTop, ∀ M ≥ 2, valid x n M) : BothGrids r b (y x) := by
    apply screened_grids.{u}
    filter_upwards [hx] with n hn M hm
    exact (hn M hm).2.1
  refine ⟨fun n M => (measurable_of_finite (fun i => read ((w n M).issue i))).comp
      (hg n M).1,⟨G,hG,hpG,?_⟩,?_⟩
  · intro x hx
    have h (n M : ℕ) (hn : 0 < n) (hm : 2 ≤ M) : valid x n M :=
      not_not.mp (hgG x hx n M hn hm)
    refine ⟨h,hc x ?_,?_⟩
    · filter_upwards [eventually_gt_atTop 0] with n hn M hm
      exact h n M hn hm
    · intro m hm ε
      apply samples (b := curve b m) _ ε
      intro n hn
      rcases (h n (m n) hn.1 hn.2).2.2 with he|he
      · exact he.1
      · exact False.elim (hm n hn he.1)
  · filter_upwards [ha] with x hx
    have h : ∀ᶠ n in atTop, ∀ M ≥ 2, valid x n M := by
      filter_upwards [hx] with n hn M hm
      exact not_not.mp (hn M hm)
    exact ⟨h,hc x h⟩

end
end MinimaxTesting.Joint
