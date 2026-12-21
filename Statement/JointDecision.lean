import Statement
import Statement.JointLaw
import Statement.PilotJoint

/-! Two modes for the same integer procedure. The unknown-scale mode
carries the quiet-cell exception. The promised mode never needs it. -/
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace MinimaxTesting.Joint
open Work.Path AllCells Pilot Prefix
noncomputable section
universe u

def low {M : ℕ} (s : ℕ) (p : Fin M → Fin M → ℝ) :=
  ∀ i j, i ≠ j → p i j ≤ 2 * (1/2:ℝ)^s

def algorithm {M : ℕ} (n s L Q : ℕ) (p : Fin M → Fin M → ℝ)
    (z : Pairs M → ℕ → ℝ) : Law :=
  if low s p then stop else positive ⟨n,M,s,budget L n M,Q⟩ z

variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

def Reading (s : ℕ) (p : Fin M → Fin M → ℝ) :=
  ∀ i j, i ≠ j → |p i j-E.letterOverlap E.meanLaw i j| ≤ (1/2:ℝ)^s

def Promise (b : ℕ) :=
  (∀ i j, i ≠ j → E.letterOverlap E.meanLaw i j = 0) ∨
    ∃ i j, i ≠ j ∧ (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j

def Works (s L Q : ℕ) (p : Fin M → Fin M → ℝ)
    (z : Pairs M → ℕ → ℝ) (soft : Prop) : Prop :=
  Good E L Q soft (algorithm n s L Q p z) ∧
  (¬low s p → Delivered E s (budget L n M) Q z)

theorem high {s L Q : ℕ} (hl : 0 < L) (hq : granularity M ≤ Q)
    (p : Fin M → Fin M → ℝ) (z : Pairs M → ℕ → ℝ) (hp : Reading E s p)
    (hz : ¬low s p → Replies E s Q z) (h : ¬low s p) (soft : Prop) :
    Works E s L Q p z soft := by
  have hh := h
  unfold low at hh
  push Not at hh
  obtain ⟨i,j,hij,hv⟩ := hh
  have hi : (1/2:ℝ)^s ≤ E.letterOverlap E.meanLaw i j := by
    linarith [(abs_le.mp (hp i j hij)).2]
  have hd := delivered E s _ Q (budget_pos hl E.n_pos E.M_ge_two) hq i j hij hi z (hz h)
  refine ⟨?_,fun _ => hd⟩
  rw [algorithm,ite_eq_right h]
  exact positive_good E soft hd

theorem quiet_zero {L Q : ℕ} (h : ∀ i j, i ≠ j → E.letterOverlap E.meanLaw i j = 0) :
    Good E L Q False stop := by
  obtain ⟨hr,ha⟩ := no_pair E h
  have hv := ha.1
  simp only [mul_zero,sub_zero,max_self] at hv
  have ht := E.fourierConverse_bounds E.meanLaw E.meanLaw_spec.1
  have hz := le_antisymm (ht.2.2.1.trans_eq hr) ht.1.1
  refine ⟨∅,by rw [Finset.sum_empty]; positivity,fun _ _ => ?_⟩
  have he : read (some (0,1)) = 0 := by simp [read,Work.fraction]
  change Sound.{u} _ _ _ _ _ _ _ (some (0,1))
  refine ⟨⟨_,rfl,by decide⟩,?_⟩
  rw [he]
  refine ⟨⟨_,hv,Or.inl rfl⟩,Or.inl ⟨bounds hv,?_⟩⟩
  simp [Direct,hz,hr]

theorem fixed (b L Q : ℕ) (hl : 0 < L) (hq : granularity M ≤ Q)
    (p : Fin M → Fin M → ℝ) (z : Pairs M → ℕ → ℝ) (hp : Reading E (b+2) p)
    (he : Promise E b) (hz : ¬low (b+2) p → Replies E (b+2) Q z) :
    Works E (b+2) L Q p z False := by
  by_cases h : low (b+2) p
  · refine ⟨?_,fun hh => False.elim (hh h)⟩
    rw [algorithm,ite_eq_left h]
    exact quiet_zero E ((promised E b p hp he).2.mp h)
  exact high E hl hq p z hp hz h _

theorem free (s L Q : ℕ) (hl : 0 < L) (hq : granularity M ≤ Q)
    (p : Fin M → Fin M → ℝ) (z : Pairs M → ℕ → ℝ) (hp : Reading E (bits n M s) p)
    (hz : ¬low (bits n M s) p → Replies E (bits n M s) Q z) :
    Works E (bits n M s) L Q p z (low (bits n M s) p) := by
  by_cases h : low (bits n M s) p
  · refine ⟨?_,fun hh => False.elim (hh h)⟩
    rw [algorithm,ite_eq_left h]
    have he : read (some (0,1)) = 0 := by simp [read,Work.fraction]
    have hs := ((screen E s p hp).2 h).2.1
    have hb := ((screen E s p hp).2 h).1
    have hr : E.minimaxRisk ≤ tiny n := hb.le.trans (mul_le_of_le_one_right
      (by unfold tiny; positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    refine ⟨∅,by rw [Finset.sum_empty]; positivity,fun _ _ => ?_⟩
    change Sound.{u} _ _ _ _ _ _ _ (some (0,1))
    refine ⟨⟨_,rfl,by decide⟩,?_⟩
    rw [he]
    exact ⟨hs,Or.inr ⟨h,rfl,hr⟩⟩
  exact high E hl hq p z hp hz h _

end
end MinimaxTesting.Joint
