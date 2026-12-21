import Statement
import Statement.MaskTail
import Statement.MaskPairs

/-! Relative remainder for translated word masks. -/

set_option autoImplicit false
open Finset
open scoped Classical

namespace MinimaxTesting.Mask
open Agreement
noncomputable section

/-- L = m q² in the odds L/n. -/
def wordRate (n q : ℕ) (m : ℝ) : ℝ := m*q^2 / (n + m*q^2)

variable {n q : ℕ} {m : ℝ}

theorem wordRate_open (hn : 2 ≤ n) (hq : 0 < q) (hm : 2 ≤ m) :
    wordRate n q m ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 0 < m := by linarith
  unfold wordRate
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem wordRate_mem (hn : 2 ≤ n) (hq : 0 < q) (hm : 2 ≤ m) :
    wordRate n q m ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (wordRate_open hn hq hm)

theorem wordRate_odds (hn : 2 ≤ n) (hq : 0 < q) (hm : 2 ≤ m) :
    (n : ℝ) * (wordRate n q m / q) / (1 - wordRate n q m) = m * q := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 0 < m := by linarith
  have hd : 0 < 1 - wordRate n q m := sub_pos.mpr (wordRate_open hn hq hm).2
  apply (div_eq_iff hd.ne').mpr
  unfold wordRate
  field_simp
  ring

theorem wordRate_blank (hn : 2 ≤ n) (hq : 0 < q) (hm : 2 ≤ m) :
    1 / (1 + m * q^2) ≤ 1 - wordRate n q m := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : 0 < m := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  unfold wordRate
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)-1 by linarith)
    (show 0 ≤ m*q^2 by positivity)]

private theorem remainder_estimate (hq : 0 < (q : ℝ)) (hm : 2 ≤ m) (hmq : m^2 ≤ q) :
    m * q / (q : ℝ)^2 ≤ 1/2 ∧
    (4/(m*q)^2 + 4*(q : ℝ)/(m*q)) + (m*q / (q : ℝ)^2)/3 ≤ 9/m := by
  have hm0 : 0 < m := by linarith
  have hq1 : 1 ≤ (q : ℝ) := by nlinarith
  have h : m * q / (q : ℝ)^2 ≤ 1/m := by
    field_simp
    exact hmq
  refine ⟨h.trans (one_div_le_one_div_of_le (by norm_num) hm), ?_⟩
  have ha : 4/(m*(q : ℝ))^2 ≤ 4/m := by
    refine div_le_div_of_nonneg_left (by norm_num) hm0 ?_
    rw [mul_pow]
    refine le_trans (b := m^2) (by nlinarith) ?_
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hq1)
  have hb : 4*(q : ℝ)/(m*q) = 4/m := by field_simp
  linarith [show 9/m = 4/m + 4/m + 1/m by ring, show 0 < 1/m by positivity]

variable {F : Type*} [Fintype F] [Nonempty F] {M : ℕ}
variable (hM : 4 * Fintype.card F ^ 6 ≤ M)
variable [NeZero M] [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
variable (P : Law (F → F)) (hP : SamePairs P.val (uniform (F → F)))

include hP in
/-- Bound every term outside the two-word contribution, including zero and one
informative observations, uniformly over all n ≥ 2. -/
theorem normalized_remainder (hn : 2 ≤ n) (hm : 2 ≤ m) (hmq : m^2 ≤ Fintype.card F)
    {p : ℝ} (hp : p = 0 ∨ 1 ≤ p) :
    let q := Fintype.card F
    let ρ := wordRate n q m
    let D := words hM (wordRate_mem hn (Fintype.card_pos (α := F)) hm)
    let w := bin (1-ρ) (ρ/q) n 2
    let hn0 : 0 < n := by omega
    0 < w ∧ score (row D P hn0) p / w - moment D P p 2 ∈ Set.Icc (0 : ℝ) (9/m) := by
  intro q ρ D w hn0
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fintype.card_pos (α := F))
  have hr : ρ ∈ Set.Ioo (0 : ℝ) 1 := wordRate_open hn (Fintype.card_pos (α := F)) hm
  have hw : 0 < w := bin_pos (sub_pos.mpr hr.2) (div_pos hr.1 hq) hn
  have he : (n : ℝ) * (ρ/q) / (1-ρ) = m*q := wordRate_odds hn (Fintype.card_pos (α := F)) hm
  obtain ⟨hd,hs⟩ := remainder_estimate hq hm hmq
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hz : gap p M / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (gap_nonneg hp _) hM0.le, (div_le_one hM0).mpr (gap_le_card p _)⟩
  have hbound := off_pair_bounds hn (sub_pos.mpr hr.2) (div_pos hr.1 hq) hq
    (by rw [he]; exact hd) hz (m := moment D P p)
    (fun l => (moment_bounds hM _ P hP hp l).1) (by rw [moment_one]; exact gap_le_card _ _)
    (moment_geometric hM _ P hP hp)
  dsimp only at hbound
  rw [he] at hbound
  have hval : D.rate = ρ := rfl
  refine ⟨hw, ?_⟩
  rw [score_series D P (words_separated hM _) hn0 hp, hval]
  constructor
  · rw [sub_nonneg, le_div_iff₀ hw, mul_comm]
    exact sub_nonneg.mp hbound.1
  · rw [sub_le_iff_le_add, div_le_iff₀ hw, add_mul]
    change _ - w * moment D P p 2 ∈ _ at hbound
    linarith [hbound.2.trans (mul_le_mul_of_nonneg_left hs hw.le)]

end
end MinimaxTesting.Mask
