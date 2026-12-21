import Statement
import Statement.AgreementScale
import Statement.AgreementTail
import Statement.Imports.Residues

/-! Adaptive precision obstruction in every sufficiently large cell and along
both the exponential and linear ceiling paths. -/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

variable {n M t k : ℕ}

/-- In this cell there is one public experiment design for which every exact
scalar procedure of the stated depth misses both targets on some hidden law. -/
def Difficult (n M k : ℕ) : Prop :=
  ∃ (_ : NeZero M) (hn : 0 < n) (F : Type) (_ : Fintype F) (_ : Field F)
    (D : Mask.Design (F → F) M (Fintype.card F)),
    D.rate = 1 / (2 * (n:ℝ)) ∧ Fintype.card F ^ 8 ≤ M ∧ M ≤ Fintype.card F ^ 16 ∧
    ∀ [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
      (P : Probe (Mask.Query (F → F) M) ℝ k),
      ∃ p : Mask.Law (F → F),
        let E := Mask.row D p hn
        let y := P.run (maskOracle D p hn)
        SamePairs p.val (uniform (F → F)) ∧
        (∀ i j, 1 / 2 ≤ E.letterOverlap E.meanLaw i j) ∧
        1 / (4 * (M : ℝ)) < |y - E.minimaxRisk| ∧
        1 / (4 * (M : ℝ)) < |y - E.powerConverse E.meanLaw ((M : ℝ)+2)|

private theorem separation_threshold {q : ℕ} (hq : 0 < q)
    (h : 1280 * q^2 * t.factorial < M) :
    2 * (5 / (4 * (M : ℝ))) < 1 / (512 * (q : ℝ)^2 * t.factorial) := by
  have hc : (1280 : ℝ) * q^2 * t.factorial < M := by exact_mod_cast h
  have hp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hf : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp
  linarith

/-- Explicit sufficient parameter conditions for an arbitrary sample size. -/
theorem difficult_of_field (F : Type) [Fintype F] [Field F] (hn : 2 ≤ n)
    (hlo : Fintype.card F ^ 8 ≤ M) (hhi : M ≤ Fintype.card F ^ 16)
    (hM : 4 * Fintype.card F ^ 6 ≤ M) (ht : 2 ≤ t) (hq : 4*t^2 ≤ Fintype.card F)
    (hbig : 512 * t.factorial ≤ Fintype.card F)
    (hk : 2 * (k + Fintype.card F ^ 4 + 1)^2 * (48*t.factorial)^3 ≤ Fintype.card F ^ t)
    (hprec : 1280 * Fintype.card F ^ 2 * t.factorial < M) : Difficult n M k := by
  let _ : NeZero M := ⟨by omega⟩
  have hn' : 0 < n := by omega
  let U := uniformWords F
  let D := Mask.words hM (rate_mem n hn)
  refine ⟨inferInstance, hn', F, inferInstance, inferInstance, D, rfl, hlo, hhi, ?_⟩
  intro _ _ P
  let y := P.run (maskOracle D U hn')
  obtain ⟨p, hr, hm, hg⟩ := uniform_trace hM hn ht hq hbig hk P
  have h : 2 * (5 / (4 * (M : ℝ))) <
      |(Mask.row D U hn').minimaxRisk - (Mask.row D p hn').minimaxRisk| :=
    (separation_threshold Fintype.card_pos hprec).trans_le hg
  have ho (a : Mask.Law (F → F)) (i j : Fin M) :
      1 / 2 ≤ (Mask.row D a hn').letterOverlap (Mask.row D a hn').meanLaw i j := by
    apply le_trans _ (Mask.row_overlap D a hn' i j)
    change (1 / 2 : ℝ) ≤ 1 - rate n
    linarith [rate_half n hn]
  by_cases he : 5 / (4 * (M : ℝ)) < |y - (Mask.row D U hn').minimaxRisk|
  · exact ⟨U, fun _ _ _ _ => rfl, ho U, misses_both _ _ he⟩
  refine ⟨p, hm, ho p, misses_both _ _ ?_⟩
  have ha := abs_sub_le (Mask.row D U hn').minimaxRisk y (Mask.row D p hn').minimaxRisk
  rw [abs_sub_comm _ y] at ha
  change 5 / (4 * (M : ℝ)) < |P.run (maskOracle D p hn') - (Mask.row D p hn').minimaxRisk|
  rw [hr]
  change 5 / (4 * (M : ℝ)) < |y - (Mask.row D p hn').minimaxRisk|
  linarith

/-- The label threshold depends only on the polynomial degree. -/
theorem difficult_large {a : ℕ} (ha : 1 ≤ a) (hn : 2 ≤ n)
    (hM : (2 * fieldFloor a)^8 ≤ M) (hk : k ≤ M^a) : Difficult n M k := by
  obtain ⟨q,hp,hq,hlo,hhi⟩ := prime_scale (L := fieldFloor a)
    (by unfold fieldFloor; omega) hM
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨ht, hs, hr, hb, hprec, hc⟩ := scale_budget ha hq hlo hhi hk
  apply difficult_of_field (ZMod q) (t := 16*(2*a)+1) hn
  all_goals first | assumption | rwa [ZMod.card]

/-- Each growth law and rate loses every fixed polynomial budget in n+M on all
sufficiently large cells. This concerns high numerical accuracy alone. -/
theorem difficult_paths (a : ℕ) (b : Bool) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n in atTop, Difficult n (Realization.size b γ n)
      ((n + Realization.size b γ n)^a) := by
  let d := 3*a + 1
  have ht := Realization.size_tendsto hγ b
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop ((2*fieldFloor d)^8)),
    ht.eventually (eventually_ge_atTop 1), path_budget a b hγ] with n hn hM hpos hk
  exact difficult_large (a := d) (by unfold d; omega) hn hM
    (hk.trans (Nat.pow_le_pow_right hpos (Nat.le_succ _)))

/-- Joint replay target for the finite and both path obstructions. The definition
of Difficult includes the full quantifiers over trees and hidden laws. -/
theorem paths_obstruction :
    (∀ a n M k : ℕ, 1 ≤ a → 2 ≤ n → (2 * fieldFloor a)^8 ≤ M →
      k ≤ M^a → Difficult n M k) ∧
    ∀ (a : ℕ) (b : Bool) (γ : ℝ), 0 < γ →
      ∀ᶠ n in atTop, Difficult n (Realization.size b γ n)
        ((n + Realization.size b γ n)^a) := by
  exact ⟨fun _ _ _ _ => difficult_large, fun a b _ => difficult_paths a b⟩

end
end MinimaxTesting.Agreement
