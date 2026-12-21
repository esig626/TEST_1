import Statement
import Statement.AgreementRisk
import Statement.AgreementBinomial
import Statement.MaskPairs

/-! Uniform control of the terms involving three or more informative draws. -/

set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

variable {F : Type*} [Fintype F] [Field F]
variable {M n t k : ℕ} [NeZero M] [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
variable (hM : 4 * Fintype.card F ^ 6 ≤ M)

/-- Separate the risk into a fixed term, the no-agreement probability and a
nonnegative remainder bounded uniformly over all sample sizes and hidden laws. -/
theorem risk_tail (hn : 2 ≤ n) (p : Mask.Law (F → F)) (hp : SamePairs p.val (uniform (F → F))) :
    let q := Fintype.card F
    let ρ := rate n
    let D := Mask.words hM (rate_mem n hn)
    ∃ r ∈ Set.Icc (0:ℝ) (1 / (q:ℝ)^3),
      (Mask.row D p (show 0 < n by omega)).minimaxRisk =
        (1-ρ)^n * (Mask.gap 0 M / M) +
        Mask.bin (1-ρ) (ρ/q) n 1 * Mask.gap 0 q +
        Mask.bin (1-ρ) (ρ/q) n 2 * noAgreement p.val + r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro q ρ D
  have hρ := rate_mem (m+2) hn
  have he : Mask.moment D p 0 2 = noAgreement p.val := by
    rw [Mask.moment_pair hM hρ, ← hp.excess p.total]
    simp only [Mask.gap, ite_true, equalSet, mul_sum, mul_assoc]
    rfl
  have ht (l : ℕ) : Mask.moment D p 0 (l+3) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Mask.moment_bounds hM hρ p hp (Or.inl rfl) (l+2)).1,
      (Mask.moment_half hM hρ p hp (Or.inl rfl) (l+1)).trans (by norm_num)⟩
  refine ⟨_, tail_bound m (q := q) Fintype.card_pos hρ (Mask.moment D p 0) ht, ?_⟩
  have hs := Mask.score_series D p (Mask.words_separated hM hρ) (show 0 < m+2 by omega)
    (p := 0) (Or.inl rfl)
  rw [Mask.score, ite_eq_left rfl, sum_range_succ', sum_range_succ', Mask.moment_one,
    he, show D.rate = ρ by rfl] at hs
  rw [hs]
  unfold ρ
  ring

private theorem tail_transfer {B q f u v r s b : ℝ} (hq : 0 < q) (hf : 0 < f)
    (ht : 512*f ≤ q) (hb : 1 / (32*q^2) ≤ b)
    (hg : 1 / (8*f) ≤ |u-v|) (hr : r ∈ Set.Icc 0 (1/q^3)) (hs : s ∈ Set.Icc 0 (1/q^3)) :
    1 / (512*q^2*f) ≤ |(B + b*u + r) - (B + b*v + s)| := by
  have hc : 1 / (256*q^2*f) ≤ b * |u-v| := by
    convert mul_le_mul hb hg (by positivity) (by linarith [show 0 < 1 / (32*q^2) by positivity])
      using 1
    field_simp
    ring
  have hd : |r-s| ≤ 1 / q^3 :=
    abs_le.mpr ⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.1]⟩
  have he : 1 / q^3 ≤ 1 / (512*q^2*f) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg q)]
  have hl := abs_sub_le (B+b*u+r - (B+b*v+s)) (0:ℝ) (r-s)
  rw [sub_zero, zero_sub, abs_neg, show B+b*u+r - (B+b*v+s) - (r-s) = b*(u-v) by ring,
    abs_mul, abs_of_nonneg (le_trans (by positivity) hb)] at hl
  have hsplit : 1 / (256*q^2*f) = 2 * (1 / (512*q^2*f)) := by field_simp; ring
  linarith

/-- For any sample size at least two use probability 1/(2n) of a nonblank.
The two selected inputs have the same output and separated actual minimax risks. -/
theorem uniform_trace {Y : Type*} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hq : 4 * t ^ 2 ≤ Fintype.card F) (hbig : 512 * t.factorial ≤ Fintype.card F)
    (hk : 2 * (k + Fintype.card F ^ 4 + 1)^2 * (48 * t.factorial)^3 ≤ Fintype.card F ^ t)
    (P : Probe (Mask.Query (F → F) M) Y k) :
    let q := Fintype.card F
    let D := Mask.words hM (rate_mem n hn)
    let U := uniformWords F
    let hn' := (show 0 < n by omega)
    ∃ p : Mask.Law (F → F),
      P.run (maskOracle D p hn') = P.run (maskOracle D U hn') ∧ SamePairs p.val U.val ∧
      1 / (512 * (q:ℝ)^2 * t.factorial) ≤
        |(Mask.row D U hn').minimaxRisk - (Mask.row D p hn').minimaxRisk| := by
  intro q D U hn'
  obtain ⟨_, p, hr, hm, _, hg⟩ := mask_transcript rfl ht hq hk hn' D P
  refine ⟨p, hr, hm, ?_⟩
  obtain ⟨r, hur, hu⟩ := risk_tail hM hn U (fun _ _ _ _ => rfl)
  obtain ⟨s, hps, hp⟩ := risk_tail hM hn p hm
  rw [hu, hp]
  apply tail_transfer _ _ _ (scaled_two hn (q := q) Fintype.card_pos) hg hur hps
  · exact_mod_cast Fintype.card_pos
  · exact_mod_cast Nat.factorial_pos t
  · exact_mod_cast hbig

end
end MinimaxTesting.Agreement
