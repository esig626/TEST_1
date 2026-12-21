import Statement
import Statement.Direct.Target
import Statement.FormalConverse
import Mathlib.Data.EReal.Inv
import Mathlib.Computability.Halting

/-!
D4-04. Reduction from two threshold tests of the frozen constraint. Supplying a
computable family of laws that satisfies the tests is a separate obligation.
-/

set_option autoImplicit false
open MeasureTheory Nat.Partrec
open scoped Classical

namespace MinimaxTesting.Direct.Separation
noncomputable section
universe u v

/-- The exact left side, preserving both suprema and the maximum in each term. -/
def score {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M)
    (ε : ℝ) : EReal :=
  ⨆ w : Weights M, ∑ c : Fin M,
    ⨆ order : Set.Ioi (1 : ℝ), contribution ε (E.sampleLaw c) (E.mixture w) order

variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

theorem score_antitone (E : Experiment X n M) {ε η : ℝ}
    (hε : 0 ≤ ε) (he : ε ≤ η) (hη : η ≤ 1) :
    score E η ≤ score E ε := by
  refine iSup_mono fun w => Finset.sum_le_sum fun c _ => iSup_mono fun a => ?_
  have ha : 0 ≤ a.val - 1 := sub_nonneg.mpr a.property.le
  have hp : 0 ≤ a.val := zero_le_one.trans a.property.le
  unfold contribution
  dsimp only
  apply max_le_max
  · exact mul_le_mul_of_nonneg_right
      (EReal.coe_le_coe_iff.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hη)
        (sub_le_sub_left he 1) (div_nonneg hp ha))) (EReal.coe_ennreal_nonneg _)
  · exact EReal.sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
      (EReal.coe_le_coe_iff.mpr (Real.rpow_le_rpow hε he (div_nonneg ha hp)))
      (EReal.coe_ennreal_nonneg _))

theorem threshold_lower (E : Experiment X n M) {η : ℝ}
    (hη : η ≤ 1) (h : 1 < score E η) : η ≤ E.mixtureConverse := by
  change η ≤ sInf E.admissible
  refine le_csInf ⟨1, E.one_admissible⟩ ?_
  intro ε hε
  exact le_of_not_gt fun he => h.not_ge
    ((score_antitone E hε.1.1.le he.le hη).trans hε.2)

theorem threshold_upper (E : Experiment X n M) {η : ℝ}
    (hη : η ∈ Set.Ioc (0 : ℝ) 1) (h : score E η ≤ 1) : E.mixtureConverse ≤ η :=
  E.mixtureConverse_le ⟨hη, h⟩

/-- A computable sequence of nonnegative real reports, with integer answers
at absolute error one after multiplication by a requested natural scale. -/
def Numeric (y : Code → ℝ) : Prop :=
  ∃ f : Code → ℕ → ℕ, Computable₂ f ∧
    ∀ c k, |(f c k : ℝ) - k * y c| ≤ 1

/-- The missing two tests for the D2-05 family, on input zero. -/
def Tests (E : Code → Experiment X 2 6) : Prop :=
  (∀ c, (c.eval 0).Dom → score (E c) (4 / 5) ≤ 1) ∧
  (∀ c, ¬ (c.eval 0).Dom → 1 < score (E c) (1601 / 2000))

theorem no_numeric (E : Code → Experiment X 2 6) (ht : Tests E)
    (δ : Accuracy) (hd : δ.val < 1 / 399) (y : Code → ℝ)
    (hy : ∀ c, Within δ (E c).mixtureConverse (y c)) : ¬ Numeric y := by
  rintro ⟨f, hf, herr⟩
  have low (c : Code) (hc : (c.eval 0).Dom) : y c ≤ 4 / 5 :=
    (sub_nonneg.mp (hy c).1).trans (threshold_upper (E c)
      (by constructor <;> norm_num) (ht.1 c hc))
  let gap := (1 - 399 * δ.val) / 2000
  have gap_pos : 0 < gap := by dsimp [gap]; linarith
  have high (c : Code) (hc : ¬ (c.eval 0).Dom) : 4 / 5 + gap ≤ y c := by
    have hb := threshold_lower (E c) (by norm_num : (1601 : ℝ) / 2000 ≤ 1) (ht.2 c hc)
    have hacc := (hy c).2.trans (mul_le_mul_of_nonneg_left
      (min_le_right _ _) δ.property.1.le)
    have haux := mul_le_mul_of_nonneg_left hb δ.property.1.le
    dsimp [gap]
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (5 * gap))
  have hgap := (div_lt_iff₀ (by positivity : 0 < 5 * gap)).mp hk
  have hpred : ComputablePred fun c => f c (5*k) ≤ 4*k + 1 := by
    have hcmp : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
      Primrec.nat_le.computablePred.decide
    exact (hcmp.comp ((hf.comp Computable.id (Computable.const (5*k))).pair
      (Computable.const (4*k+1)))).computablePred
  apply ComputablePred.halting_problem 0
  refine hpred.of_eq fun c => ?_
  have he := abs_le.mp (herr c (5*k))
  push_cast at he
  constructor
  · intro h
    by_contra hc
    have hh := mul_le_mul_of_nonneg_left (high c hc) (Nat.cast_nonneg (α := ℝ) k)
    have h' : (f c (5*k) : ℝ) ≤ 4 * (k : ℝ) + 1 := by exact_mod_cast h
    linarith
  · intro hc
    have hl := mul_le_mul_of_nonneg_left (low c hc) (Nat.cast_nonneg (α := ℝ) k)
    have h' : (f c (5*k) : ℝ) ≤ 4 * (k : ℝ) + 1 := by linarith
    exact_mod_cast h'

/-- Only for models whose admissible programs give effective numerical reports
on this family. This hypothesis is stronger than the open scope in the brief. -/
theorem restricted_model (A : Model.{u,v}) (E : Code → Experiment X 2 6)
    (ht : Tests E) (δ : Accuracy) (hd : δ.val < 1 / 399)
    (hnum : ∀ p, A.permitted p → Numeric (fun c => A.run p δ (E c))) :
    Impossible A := by
  rintro ⟨p, hp, _, h⟩
  refine no_numeric E ht δ hd _ ?_ (hnum p hp)
  intro c
  rcases h with h | h
  · have hu : (E c).mixtureConverse ≤ 1 :=
      (E c).mixtureConverse_le (E c).one_admissible
    have hl : 0 ≤ (E c).mixtureConverse := by
      change (0 : ℝ) ≤ sInf (E c).admissible
      exact le_csInf ⟨1, (E c).one_admissible⟩ fun _ hε => hε.1.1.le
    dsimp only [Within]
    rw [h δ (E c), sub_self]
    exact ⟨le_rfl, mul_nonneg δ.property.1.le (le_min hl (sub_nonneg.mpr hu))⟩
  · exact h δ (E c)

end
end MinimaxTesting.Direct.Separation
