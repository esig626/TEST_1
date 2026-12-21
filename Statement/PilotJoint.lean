import Statement
import Statement.PilotProgram

/-! On every cell the pilot either screens the risk directly or supplies
the scale for the positive-pair program. No prefix accuracy is needed on
a quiet cell. A separate promise makes the zero decision exact. -/
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace MinimaxTesting.Pilot
open Prefix AllCells
noncomputable section
universe u

def resolve {M : ℕ} (n s L Q : ℕ) (p : Fin M → Fin M → ℝ) (z : Pairs M → ℕ → ℝ) :
    Output :=
  if quiet (n := n) s p then silence
  else active ⟨n,M,bits n M s,budget L n M,Q⟩ z

def ScreenProgram : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)
    (s L Q : ℕ), 0 < L → granularity M ≤ Q →
    ∀ (p : Fin M → Fin M → ℝ) (z : Pairs M → ℕ → ℝ),
    (∀ i j, i ≠ j → |p i j - E.letterOverlap E.meanLaw i j| ≤ radius n M s) →
    (¬quiet (n := n) s p → Replies E (bits n M s) Q z) →
    Accept.{u} L n M E.minimaxRisk E.mixtureConverse (resolve n s L Q p z)

theorem screen_program : ScreenProgram.{u} := by
  intro X ms M n E s L Q hl hq p z hp hz
  obtain ⟨ha,hb⟩ := screen E s p hp
  unfold resolve
  split
  next ht => exact accept_quiet (hb ht).2.1
  next ht =>
    have hr := hz ht
    unfold quiet at ht
    push Not at ht
    obtain ⟨i,j,hij,h⟩ := ht
    exact active_accept E _ L Q hl hq i j hij (ha i j hij h) z hr

def Promised : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)
    (b : ℕ) (p : Fin M → Fin M → ℝ),
    (∀ i j, i ≠ j → |p i j - E.letterOverlap E.meanLaw i j| ≤ (1/2:ℝ)^(b+2)) →
    ((∀ i j, i ≠ j → E.letterOverlap E.meanLaw i j = 0) ∨
      ∃ i j, i ≠ j ∧ (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j) →
    let δ := (1/2:ℝ)^(b+2)
    (∀ i j, i ≠ j → 2*δ < p i j → δ ≤ E.letterOverlap E.meanLaw i j) ∧
    ((∀ i j, i ≠ j → p i j ≤ 2*δ) ↔
      (∀ i j, i ≠ j → E.letterOverlap E.meanLaw i j = 0))

theorem promised : Promised.{u} := by
  intro X ms M n E b p hp he δ
  have hu : (1/2:ℝ)^b = 4*δ := by unfold δ; rw [pow_add]; ring
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨?_,?_,?_⟩
  · intro i j hij h
    linarith [(abs_le.mp (hp i j hij)).2]
  · intro h
    rcases he with he|⟨i,j,hij,hb⟩
    · exact he
    exfalso
    linarith [h i j hij,(abs_le.mp (hp i j hij)).1]
  · intro h i j hij
    linarith [h i j hij,(abs_le.mp (hp i j hij)).2]

def Joint : Prop := ScreenProgram.{u} ∧ ArrayClaim.{u} ∧ Promised.{u}

theorem joint : Joint.{u} := ⟨screen_program,array_claim,promised⟩

end
end MinimaxTesting.Pilot
