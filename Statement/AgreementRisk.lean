import Statement
import Statement.AgreementMask
import Statement.AgreementAccuracy
import Statement.MaskSeries

/-! Two observations suffice for an adaptive precision obstruction for the
unrestricted minimax risk and for the optimized power score. -/

set_option autoImplicit false
open MeasureTheory Finset
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

variable {F : Type*} [Fintype F] [Field F]
variable {M t k : ℕ} [NeZero M] [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
variable (hM : 4 * Fintype.card F ^ 6 ≤ M)

/-- For two draws, fixing the uniform marginals leaves only the no-agreement
probability in the term depending on the hidden word law. -/
theorem risk_two {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (p : Mask.Law (F → F)) (hp : SamePairs p.val (uniform (F → F))) :
    let q := Fintype.card F
    let D := Mask.words hM hρ
    (Mask.row D p (show 0 < 2 by decide)).minimaxRisk =
      (1-ρ)^2 * (Mask.gap 0 M / M) +
      Mask.bin (1-ρ) (ρ/q) 2 1 * Mask.gap 0 q +
      (ρ/q)^2 * noAgreement p.val := by
  intro q D
  have he : Mask.moment D p 0 2 = noAgreement p.val := by
    rw [Mask.moment_pair hM hρ, ← hp.excess p.total]
    simp only [Mask.gap, ite_true, equalSet, mul_sum, mul_assoc]
    rfl
  have hs := Mask.score_series D p (Mask.words_separated hM hρ) (show 0 < 2 by decide)
    (p := 0) (Or.inl rfl)
  rw [Mask.score, ite_eq_left rfl, sum_range_succ, sum_range_succ, sum_range_zero,
    zero_add, Mask.moment_one, he, ← add_assoc] at hs
  have hrate : D.rate = ρ := rfl
  have hb : Mask.bin (1-ρ) (ρ/q) 2 2 = (ρ/q)^2 := by simp [Mask.bin]
  rw [hrate, hb] at hs
  exact hs

private theorem half_rate : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

/-- A fixed mask design with blank probability one half. -/
def halfMask : Mask.Design (F → F) M (Fintype.card F) := Mask.words hM half_rate

/-- The scalar-query outputs coincide on two actual experiments whose risks
are separated by at least the stated nonzero amount. -/
theorem risk_trace {Y : Type*} (ht : 2 ≤ t) (hq : 4 * t ^ 2 ≤ Fintype.card F)
    (hk : 2 * (k + Fintype.card F ^ 4 + 1)^2 * (48 * t.factorial)^3 ≤ Fintype.card F ^ t)
    (P : Probe (Mask.Query (F → F) M) Y k) :
    let D := halfMask hM
    let U := uniformWords F
    let hn := (show 0 < 2 by decide)
    ∃ p : Mask.Law (F → F),
      P.run (maskOracle D p hn) = P.run (maskOracle D U hn) ∧ SamePairs p.val U.val ∧
      1 / (32 * (Fintype.card F : ℝ)^2 * t.factorial) ≤
        |(Mask.row D U hn).minimaxRisk - (Mask.row D p hn).minimaxRisk| := by
  intro D U hn
  obtain ⟨_, p, hr, hm, _, hg⟩ := mask_transcript rfl ht hq hk hn D P
  refine ⟨p, hr, hm, ?_⟩
  have hu : SamePairs U.val (uniform (F → F)) := fun _ _ _ _ => rfl
  unfold D halfMask
  rw [risk_two hM half_rate U hu, risk_two hM half_rate p hm, add_sub_add_left_eq_sub,
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
  have hf : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hp : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  exact le_of_eq (by field_simp; ring)

private theorem threshold {q : ℕ} (hq : 0 < q) (h : 80 * q^2 * t.factorial < M) :
    2 * (5 / (4 * (M : ℝ))) < 1 / (32 * (q : ℝ)^2 * t.factorial) := by
  have hc : (80 : ℝ) * q^2 * t.factorial < M := by exact_mod_cast h
  have hp : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hf : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp
  linarith

/-- A single input defeats an estimate of either target at absolute tolerance
1/(4M). Every pair of labels has one-observation overlap at least one half. -/
theorem precision_failure (ht : 2 ≤ t) (hq : 4 * t ^ 2 ≤ Fintype.card F)
    (hk : 2 * (k + Fintype.card F ^ 4 + 1)^2 * (48 * t.factorial)^3 ≤ Fintype.card F ^ t)
    (hprec : 80 * Fintype.card F ^ 2 * t.factorial < M)
    (P : Probe (Mask.Query (F → F) M) ℝ k) :
    let D := halfMask hM
    let hn := (show 0 < 2 by decide)
    ∃ p : Mask.Law (F → F),
      let E := Mask.row D p hn
      let y := P.run (maskOracle D p hn)
      SamePairs p.val (uniform (F → F)) ∧
      (∀ i j, 1 / 2 ≤ E.letterOverlap E.meanLaw i j) ∧
      1 / (4 * (M : ℝ)) < |y - E.minimaxRisk| ∧
      1 / (4 * (M : ℝ)) < |y - E.powerConverse E.meanLaw ((M : ℝ)+2)| := by
  intro D hn
  let U := uniformWords F
  let y := P.run (maskOracle D U hn)
  obtain ⟨p, hr, hm, hg⟩ := risk_trace hM ht hq hk P
  have h : 2 * (5 / (4 * (M : ℝ))) <
      |(Mask.row D U hn).minimaxRisk - (Mask.row D p hn).minimaxRisk| :=
    (threshold Fintype.card_pos hprec).trans_le hg
  have ho (a : Mask.Law (F → F)) (i j : Fin M) :
      1 / 2 ≤ (Mask.row D a hn).letterOverlap (Mask.row D a hn).meanLaw i j := by
    apply le_trans _ (Mask.row_overlap D a hn i j)
    change (1 / 2 : ℝ) ≤ 1 - 1 / 2
    norm_num
  by_cases he : 5 / (4 * (M : ℝ)) < |y - (Mask.row D U hn).minimaxRisk|
  · exact ⟨U, fun _ _ _ _ => rfl, ho U, misses_both _ _ he⟩
  refine ⟨p, hm, ho p, misses_both _ _ ?_⟩
  have ha := abs_sub_le (Mask.row D U hn).minimaxRisk y (Mask.row D p hn).minimaxRisk
  rw [abs_sub_comm _ y] at ha
  change 5 / (4 * (M : ℝ)) < |P.run (maskOracle D p hn) - (Mask.row D p hn).minimaxRisk|
  rw [hr]
  change 5 / (4 * (M : ℝ)) < |y - (Mask.row D p hn).minimaxRisk|
  linarith

end
end MinimaxTesting.Agreement
