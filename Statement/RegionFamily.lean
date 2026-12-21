import Statement
import Statement.RateIntervals
import Statement.GridInverse

/-! Classification of all real limit sets on the two full grids together.
The forward criterion uses only Fourier scores. The converse realizes the
joint family on a single countable observation space. -/
set_option autoImplicit false
open Filter Topology
namespace MinimaxTesting.Realization
open FourierTests
noncomputable section
universe u

def rates (r : ℕ → ℕ → ℝ) (e : Bool) (x : ℝ) : Set ℝ :=
  {γ | 0 < γ ∧ onPath r (size e γ) x}

def Represented (D : Bool → ℝ → Set ℝ) : Prop :=
  ∃ q : Bool → ℕ → ℕ → ℝ, (∀ e n M, q e n M ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ e x, D e x = region e (q e) x

def Attained (D : Bool → ℝ → Set ℝ) : Prop :=
  ∃ A : Family, D = rates (risk A)

theorem criterion (r b t : ℕ → ℕ → ℝ)
    (h : ∀ n M, 0 < n → 2 ≤ M → Cell.{u} n M (r n M) (b n M) (t n M))
    (e : Bool) (x : ℝ) :
    rates r e x = region e t x := by
  ext γ
  by_cases hg : 0 < γ
  · have hm := size_tendsto hg e
    have he : ∀ᶠ n in atTop, Cell.{u} n (size e γ n) (r n (size e γ n))
        (b n (size e γ n)) (t n (size e γ n)) := by
      filter_upwards [eventually_gt_atTop 0,hm.eventually (eventually_ge_atTop 2)] with n hn hm'
      exact h _ _ hn hm'
    have ht := all_limits (m := size e γ) (r := curve r (size e γ))
      (b := curve b (size e γ)) (t := curve t (size e γ)) hm he
    rw [in_region hg]
    exact (and_iff_right hg).trans (ht.2.2.2.2.2 x)
  · exact iff_of_false (fun h => hg h.1) (fun h => hg h.1)

theorem of_cells (r b t : ℕ → ℕ → ℝ)
    (h : ∀ n M, 0 < n → 2 ≤ M → Cell.{u} n M (r n M) (b n M) (t n M)) :
    Represented (rates r) := by
  let z := fun n M => if 0 < n ∧ 2 ≤ M then t n M else 0
  have hc (n M : ℕ) (hn : 0 < n) (hm : 2 ≤ M) :
      Cell.{u} n M (r n M) (b n M) (z n M) := by
    rw [show z n M = t n M from ite_eq_left ⟨hn,hm⟩]
    exact h _ _ hn hm
  refine ⟨fun _ => z,?_,criterion r b z hc⟩
  intro e n M
  by_cases hp : 0 < n ∧ 2 ≤ M
  · have hi := Transfer.interval (cell_tests (hc n M hp.1 hp.2)).2.1
    exact ⟨hi.1,hi.2.1.trans hi.2.2.2⟩
  · simp [z,hp]

theorem attained_iff (D : Bool → ℝ → Set ℝ) : Attained D ↔ Represented D := by
  constructor
  · rintro ⟨A,rfl⟩
    refine ⟨fun _ => risk A,?_,?_⟩
    · intro e n M
      change risk A n M ∈ Set.Icc (0:ℝ) 1
      unfold risk
      split
      · exact Experiment.minimaxRisk_mem _
      · simp
    intro e x
    ext γ
    by_cases hg : 0 < γ
    · rw [in_region hg]
      exact and_iff_right hg
    · exact iff_of_false (fun h => hg h.1) (fun h => hg h.1)
  rintro ⟨q,hq,hd⟩
  obtain ⟨A,hA⟩ := grid_inverse q hq
  refine ⟨A,?_⟩
  funext e x
  rw [hd]
  ext γ
  by_cases hg : 0 < γ
  · rw [in_region hg]
    exact ((hA e γ hg).2 x).symm.trans (and_iff_right hg).symm
  · exact iff_of_false (fun h => hg h.1) (fun h => hg h.1)

end
end MinimaxTesting.Realization
