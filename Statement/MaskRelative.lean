import Statement
import Statement.MaskNormalized

/-! Relative precision of the optimized score and matched normalized word risks. -/

set_option autoImplicit false
open MeasureTheory Finset
open scoped Classical

namespace MinimaxTesting.Mask
open Agreement
noncomputable section

variable {M n t k : ℕ}

/-- A uniform *relative* comparison, also valid at risk zero. -/
theorem relative_accuracy {X : Type*} [MeasurableSpace X] (E : Experiment X n M) :
    let T := E.powerConverse E.meanLaw ((M : ℝ)+2)
    T ≤ E.minimaxRisk ∧ |E.minimaxRisk - T| ≤ E.minimaxRisk / ((M : ℝ)+2) := by
  intro T
  have hp : (1 : ℝ) ≤ M + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨ht, hs, _⟩ := E.powerConverse_bounds E.meanLaw E.ac_meanLaw hp
  have ha : 0 ≤ ((M : ℝ)+2)⁻¹ := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)) ha (sub_nonneg.mpr E.minimaxRisk_mem.2)
      zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  refine ⟨ht, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ht), div_eq_mul_inv]
  linarith

/-- Relative tolerance at polynomial degree parameter t. -/
def tolerance (t : ℕ) : ℝ := 1 / (128 * (t.factorial : ℝ))

/-- A fixed multiplier suffices for the L2-R rate whenever the alphabet is large enough. -/
def multiplier (t : ℕ) : ℕ := 288 * t.factorial

theorem multiplier_ge (t : ℕ) : 2 ≤ (multiplier t : ℝ) := by
  have h : 2 ≤ multiplier t := by unfold multiplier; have := Nat.factorial_pos t; omega
  exact_mod_cast h

theorem tolerance_pos (t : ℕ) : 0 < tolerance t := by
  have hf : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  unfold tolerance
  positivity

private theorem tolerance_le (t : ℕ) : tolerance t ≤ 1/128 := by
  have hf : 1 ≤ (t.factorial : ℝ) := by exact_mod_cast (show 1 ≤ t.factorial from Nat.factorial_pos _)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private theorem multiplier_scale (t : ℕ) : 9 / (multiplier t : ℝ) = 4 * tolerance t := by
  have hf : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  unfold multiplier tolerance
  push_cast
  field_simp
  ring

/-- Missing the risk by three times the relative tolerance on the common
two-word scale forces simultaneous failure on the risk and power score. -/
theorem misses_relative {X : Type*} [MeasurableSpace X] (E : Experiment X n M)
    {y w : ℝ} (hw : 0 < w) (hs : E.minimaxRisk / w ≤ 1)
    (hM : 128 * t.factorial ≤ M)
    (h : 3 * tolerance t < |y / w - E.minimaxRisk / w|) :
    tolerance t * E.minimaxRisk < |y - E.minimaxRisk| ∧
    tolerance t * E.powerConverse E.meanLaw ((M : ℝ)+2) <
      |y - E.powerConverse E.meanLaw ((M : ℝ)+2)| := by
  have he : 1 / ((M : ℝ)+2) ≤ tolerance t := by
    have hf : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
    have hb : 128 * (t.factorial : ℝ) ≤ M := by exact_mod_cast hM
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [← sub_div, abs_div, abs_of_pos hw, lt_div_iff₀ hw] at h
  have h₁ := mul_le_mul_of_nonneg_left ((div_le_one hw).mp hs) (tolerance_pos t).le
  obtain ⟨ht,hd⟩ := relative_accuracy E
  rw [div_eq_mul_one_div] at hd
  have h₂ := hd.trans (mul_le_mul_of_nonneg_left he E.minimaxRisk_mem.1)
  have h₃ := mul_le_mul_of_nonneg_left ht (tolerance_pos t).le
  have h₄ := abs_sub_le y (E.powerConverse E.meanLaw ((M : ℝ)+2)) E.minimaxRisk
  rw [abs_sub_comm E.minimaxRisk] at h₂
  have hpos := mul_pos (tolerance_pos t) hw
  constructor <;> linarith

variable {F : Type*} [Fintype F] [Nonempty F]
variable (hM : 4 * Fintype.card F ^ 6 ≤ M)

def relativeDesign (hn : 2 ≤ n) (t : ℕ) : Design (F → F) M (Fintype.card F) :=
  words hM (wordRate_mem hn (Fintype.card_pos (α := F)) (multiplier_ge t))

def scale (n q t : ℕ) : ℝ :=
  let ρ := wordRate n q (multiplier t)
  bin (1-ρ) (ρ/q) n 2

variable [NeZero M] [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]

theorem relative_risk (hn : 2 ≤ n) (hh : multiplier t ^ 2 ≤ Fintype.card F)
    (P : Law (F → F)) (hP : SamePairs P.val (uniform (F → F))) :
    let w := scale n (Fintype.card F) t
    let D := relativeDesign hM hn t
    let r := (row D P (show 0 < n by omega)).minimaxRisk / w
    0 < w ∧ r ≤ 1 ∧ |r - noAgreement P.val| ≤ 4 * tolerance t := by
  intro w D r
  have hq : (multiplier t : ℝ)^2 ≤ Fintype.card F := by exact_mod_cast hh
  have he : moment D P 0 2 = noAgreement P.val := by
    unfold D relativeDesign
    rw [moment_pair, ← hP.excess P.total]
    simp only [gap, ite_true, equalSet, mul_sum, mul_assoc]
    rfl
  obtain ⟨hw,hl,hu⟩ := normalized_remainder hM P hP hn (multiplier_ge t) hq
    (p := 0) (.inl rfl)
  rw [score, ite_eq_left rfl] at hl hu
  change 0 ≤ r - moment D P 0 2 at hl
  change r - moment D P 0 2 ≤ 9 / (multiplier t : ℝ) at hu
  rw [multiplier_scale] at hu
  have h2 : moment D P 0 2 ≤ 1/2 := moment_half hM _ P hP (.inl rfl) 0
  rw [← he, abs_of_nonneg hl]
  exact ⟨hw, by linarith [tolerance_le t], hu⟩

/-- A single adaptive output is identical on inputs separated by at least
eight relative tolerances on the common scale. -/
theorem relative_trace [Field F] {Y : Type*} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hq : 4 * t ^ 2 ≤ Fintype.card F) (hh : multiplier t ^ 2 ≤ Fintype.card F)
    (hk : 2 * (k + Fintype.card F ^ 4 + 1)^2 * (48*t.factorial)^3 ≤ Fintype.card F ^ t)
    (A : Probe (Query (F → F) M) Y k) :
    let w := scale n (Fintype.card F) t
    let D := relativeDesign hM hn t
    let U := uniformWords F
    let hn' : 0 < n := by omega
    let r (P : Law (F → F)) := (row D P hn').minimaxRisk / w
    ∃ P : Law (F → F), A.run (maskOracle D P hn') = A.run (maskOracle D U hn') ∧
      SamePairs P.val U.val ∧ 0 < w ∧ r U ≤ 1 ∧ r P ≤ 1 ∧
        8 * tolerance t ≤ |r U - r P| := by
  intro w D U hn' r
  obtain ⟨_,P,hr,hP,_,hg⟩ := mask_transcript rfl ht hq hk hn' D A
  obtain ⟨hw, hu, h₁⟩ := relative_risk hM hn hh U (fun _ _ _ _ => rfl)
  obtain ⟨_, hp, h₂⟩ := relative_risk hM hn hh P hP
  refine ⟨P, hr, hP, hw, hu, hp, ?_⟩
  have hscale : 1/(8*(t.factorial : ℝ)) = 16 * tolerance t := by
    have hf : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    unfold tolerance
    field_simp
    ring
  rw [hscale] at hg
  have h3 := abs_sub_le (noAgreement U.val) (r U) (noAgreement P.val)
  have h4 := abs_sub_le (r U) (r P) (noAgreement P.val)
  rw [abs_sub_comm (noAgreement U.val) (r U)] at h3
  change |r U - noAgreement U.val| ≤ _ at h₁
  change |r P - noAgreement P.val| ≤ _ at h₂
  linarith

end
end MinimaxTesting.Mask
