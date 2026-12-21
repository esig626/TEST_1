import Statement
import Statement.AllCellsTests

/-!
All finite output laws can be represented by measurable maps of a common
uniform variable. No hypotheses on the construction of such laws enter the
realization. In particular, the per-cell accuracy condition is separate.
-/

set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.AllCells
noncomputable section
universe u

/-- The successful indices of a finite output law must give approved outputs. -/
def ValidLaw (L n M : ℕ) (r b : ℝ) {N : ℕ} (w : Weights N)
    (bad : Finset (Fin N)) (y : Fin N → ℝ) : Prop :=
  (∑ i ∈ bad, w.val i) ≤ 2 / (budget L n M : ℝ) ∧
    ∀ i ∉ bad, FourierTests.Approved.{u} n M r b (y i)

/-- Lebesgue probability on the half-open unit interval, on the real line. -/
def uniform : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance uniform_probability : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform,Real.volume_Ico]

variable {N : ℕ}

/-- Partition an interval of length equal to the total mass on a finite set.
Zero weights receive empty intervals. -/
private theorem partition (w : Weights N) (j₀ : Fin N) (S : Finset (Fin N)) :
    ∃ g : ℝ → Fin N, Measurable g ∧
      (∀ x ∈ Set.Ico 0 (∑ i ∈ S, w.val i), g x ∈ S) ∧
      ∀ i ∈ S, volume.real ({x | g x = i} ∩ Set.Ico 0 (∑ k ∈ S, w.val k)) = w.val i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => j₀,measurable_const,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨g,hg,hmem,hp⟩ := ih
    let a := ∑ i ∈ S, w.val i
    have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => w.nonnegative i
    have hw := w.nonnegative j
    let g' := fun x => if x < a then g x else j
    rw [Finset.sum_insert hj, add_comm (w.val j)]
    refine ⟨g',Measurable.ite measurableSet_Iio hg measurable_const,?_,?_⟩
    · intro x hx
      by_cases h : x < a
      · exact Finset.mem_insert.mpr (.inr (by simpa [g',h] using hmem x ⟨hx.1,h⟩))
      · simp [g',h]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have he : {x | g' x = i} ∩ Set.Ico 0 (a + w.val i) = Set.Ico a (a + w.val i) := by
          ext x
          constructor
          · rintro ⟨hx,h0,h1⟩
            refine ⟨le_of_not_gt fun h => hj ?_,h1⟩
            have hx' : g x = i := by simpa [g',h] using hx
            exact hx' ▸ hmem x ⟨h0,h⟩
          · rintro ⟨h0,h1⟩
            exact ⟨ite_eq_right (not_lt.mpr h0),ha.trans h0,h1⟩
        rw [he,Real.volume_real_Ico_of_le (le_add_of_nonneg_right hw),add_sub_cancel_left]
      · have hne : j ≠ i := fun h => hj (h.symm ▸ hi)
        have he : {x | g' x = i} ∩ Set.Ico 0 (a + w.val j) =
            {x | g x = i} ∩ Set.Ico 0 a := by
          ext x
          by_cases h : x < a
          · have ht := h.trans_le (le_add_of_nonneg_right hw)
            simp [g',h,ht]
          · simp [g',h,hne]
        rw [he]
        exact hp i hi

/-- Every subcollection of indices has exactly its assigned probability. -/
theorem realize (w : Weights N) :
    ∃ g : ℝ → Fin N, Measurable g ∧
      ∀ D : Finset (Fin N), uniform.real {x | g x ∈ D} = ∑ i ∈ D, w.val i := by
  have hn : 0 < N := by
    by_contra! h
    have hz : N = 0 := by omega
    subst N
    simpa using w.sum_one
  obtain ⟨g,hg,_,hp⟩ := partition w ⟨0,hn⟩ Finset.univ
  rw [w.sum_one] at hp
  refine ⟨g,hg,fun D => ?_⟩
  have hm (i : Fin N) (_ : i ∈ D) : MeasurableSet (g ⁻¹' {i}) :=
    hg (measurableSet_singleton i)
  change uniform.real (g ⁻¹' (D : Set (Fin N))) = _
  rw [← sum_measureReal_preimage_singleton D hm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [uniform,measureReal_restrict_apply (hm i hi)]
  exact hp i (Finset.mem_univ _)

end
end MinimaxTesting.AllCells
