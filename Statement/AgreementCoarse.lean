import Statement
import Statement.AgreementPaths

/-! The precision obstruction leaves a public coarse estimate on these rows. -/

set_option autoImplicit false
open Finset MeasureTheory Filter
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

/-- The terms for zero and one informative draw use only public data. -/
def common (n M q : ℕ) : ℝ :=
  (1-rate n)^n * (Mask.gap 0 M / M) +
  Mask.bin (1-rate n) (rate n / q) n 1 * Mask.gap 0 q

private theorem first_three {n : ℕ} (hn : 2 ≤ n) :
    (1-rate n)^n + Mask.bin (1-rate n) (rate n) n 1 +
      Mask.bin (1-rate n) (rate n) n 2 ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let ρ := rate (m+2)
  have hρ : ρ ∈ Set.Icc (0:ℝ) 1 := rate_mem _ hn
  have h : (∑ l ∈ range (m+2+1), Mask.bin (1-ρ) ρ (m+2) l) = 1 := by
    have he := add_pow ρ (1-ρ) (m+2)
    rw [add_sub_cancel, one_pow] at he
    apply Eq.trans _ he.symm
    refine sum_congr rfl fun i _ => ?_
    unfold Mask.bin
    ring
  rw [sum_range_succ', sum_range_succ', sum_range_succ'] at h
  have ht : 0 ≤ ∑ l ∈ range m, Mask.bin (1-ρ) ρ (m+2) (l+1+1+1) := by
    have := sub_nonneg.mpr hρ.2
    have := hρ.1
    refine sum_nonneg fun i _ => ?_
    unfold Mask.bin
    positivity
  have hz : Mask.bin (1-ρ) ρ (m+2) 0 = (1-ρ)^(m+2) := by simp [Mask.bin]
  change (1-ρ)^(m+2) + Mask.bin (1-ρ) ρ (m+2) 1 + Mask.bin (1-ρ) ρ (m+2) 2 ≤ 1
  linarith

private theorem common_bounds {n M q : ℕ} (hn : 2 ≤ n) (hM : 2 ≤ M) (hq : 16 ≤ q) :
    1/4 ≤ common n M q ∧ 1/32 ≤ 1 - common n M q ∧
    Mask.bin (1-rate n) (rate n) n 2 ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM' : 2 ≤ (M:ℝ) := by exact_mod_cast hM
  have hq' : 16 ≤ (q:ℝ) := by exact_mod_cast hq
  have hr := rate_mem n hn
  have hb : 1/2 ≤ (1-rate n)^n := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (show -2 ≤ -rate n by linarith [hr.2]) n)
    unfold rate
    field_simp
    norm_num
  have hc : 0 ≤ Mask.bin (1-rate n) (rate n) n 1 := by
    have := sub_nonneg.mpr hr.2
    have := hr.1
    unfold Mask.bin
    positivity
  have he : common n M q = (1-rate n)^n * (1 - 1/M) +
      Mask.bin (1-rate n) (rate n) n 1 * (1 - 1/q) := by
    have hm0 : 0 < (M:ℝ) := by linarith
    have hq0 : 0 < (q:ℝ) := by linarith
    simp only [common, Mask.gap, ite_true, ite_eq_right (show M ≠ 0 by omega),
      ite_eq_right (show q ≠ 0 by omega), Mask.bin, pow_one]
    field_simp
  have hM2 : 1 / (M:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hM'
  have hq2 : 1 / (q:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h1 : 1/2 ≤ 1 - 1/(M:ℝ) := by linarith
  have h2 : 0 ≤ 1 - 1/(q:ℝ) := by linarith
  have hb0 : 0 ≤ (1-rate n)^n := by linarith
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · linarith [mul_le_mul hb h1 (by norm_num) hb0, mul_nonneg hc h2]
  · linarith [first_three hn, two_draws hn,
      mul_le_of_le_one_right hb0 (sub_le_self 1 (show 0 ≤ 1/(M:ℝ) by positivity)),
      mul_le_of_le_one_right hc (sub_le_self 1 (show 0 ≤ 1/(q:ℝ) by positivity))]
  · linarith [first_three hn]

section

variable {F : Type*} [Fintype F] [Field F]
variable {M n : ℕ} [NeZero M] [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
variable (hM : 4 * Fintype.card F ^ 6 ≤ M)

/-- This single zero-query estimate satisfies the coarse finite guarantee for
every matched law on the word design, while both risk and success stay positive. -/
theorem common_guarantee (hn : 2 ≤ n) (hq : 16 ≤ Fintype.card F)
    (p : Mask.Law (F → F)) (hp : SamePairs p.val (uniform (F → F))) :
    let q := Fintype.card F
    let R := (Mask.row (Mask.words hM (rate_mem n hn)) p (show 0 < n by omega)).minimaxRisk
    let A := common n M q
    1/4 ≤ A ∧ A ≤ R ∧ R ≤ A + 2 / (q:ℝ)^2 ∧ R ≤ 63/64 ∧ 1 - Real.sqrt (1-R) ≤ A := by
  intro q R A
  have hq' : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hM' : 2 ≤ M := by
    have := Nat.le_self_pow (by decide : 6 ≠ 0) (Fintype.card F)
    omega
  obtain ⟨ha, hs, hb⟩ := common_bounds hn hM' hq
  have hρ := rate_mem n hn
  have he : Mask.moment (Mask.words hM hρ) p 0 2 = noAgreement p.val := by
    rw [Mask.moment_pair hM hρ, ← hp.excess p.total]
    simp only [Mask.gap, ite_true, equalSet, mul_sum, mul_assoc]
    rfl
  have hZ : noAgreement p.val ∈ Set.Icc (0:ℝ) 1 := by
    rw [← he]
    exact ⟨(Mask.moment_bounds hM hρ p hp (Or.inl rfl) 1).1,
      (Mask.moment_half hM hρ p hp (Or.inl rfl) 0).trans (by norm_num)⟩
  let w := Mask.bin (1-rate n) (rate n / q) n 2
  have hw : 0 ≤ w := le_trans (by positivity) (scaled_two hn (q := q) Fintype.card_pos)
  have hu : w ≤ 1/(q:ℝ)^2 := by
    unfold w
    rw [Mask.bin, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hb (by positivity)
  obtain ⟨r, hr, hR⟩ := risk_tail hM hn p hp
  change R = A + w * noAgreement p.val + r at hR
  have hlow : A ≤ R := by linarith [mul_nonneg hw hZ.1, hr.1]
  have hhigh : R ≤ A + 2/(q:ℝ)^2 := by
    have h3 : 1/(q:ℝ)^3 ≤ 1/(q:ℝ)^2 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by decide))
    rw [show (2:ℝ) = 1+1 by norm_num, add_div]
    have hrq : r ≤ 1/(q:ℝ)^3 := hr.2
    linarith [mul_le_of_le_one_right hw hZ.2, hrq]
  have hsmall : 2/(q:ℝ)^2 ≤ 1/128 := by
    apply (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < 16^2)
      (pow_le_pow_left₀ (by norm_num) hq' 2)).trans
    norm_num
  change 1/4 ≤ A at ha
  change 1/32 ≤ 1-A at hs
  refine ⟨ha, hlow, hhigh, by linarith, ?_⟩
  have hprod := mul_le_mul ha hs (by norm_num) (by linarith)
  have hsqrt := Real.le_sqrt_of_sq_le (show (1-A)^2 ≤ 1-R by nlinarith)
  linarith

end

/-- Joint check of the two growth laws and the distinction on the same
word design between a public finite estimate and an undetected risk difference. -/
theorem precision_scope :
    (∀ a n M k : ℕ, 1 ≤ a → 2 ≤ n → (2 * fieldFloor a)^8 ≤ M →
      k ≤ M^a → Difficult n M k) ∧
    (∀ (a : ℕ) (b : Bool) (γ : ℝ), 0 < γ →
      ∀ᶠ n in atTop, Difficult n (Realization.size b γ n)
        ((n + Realization.size b γ n)^a)) ∧
    ∀ (F : Type) [Fintype F] [Field F] [MeasurableSpace (F → F)]
      [MeasurableSingletonClass (F → F)] (n M t k : ℕ) [NeZero M]
      (hM : 4 * Fintype.card F ^ 6 ≤ M) (hn : 2 ≤ n),
      let q := Fintype.card F
      let D := Mask.words hM (rate_mem n hn)
      let hn' := (show 0 < n by omega)
      let U := uniformWords F
      let R := fun p : Mask.Law (F → F) => (Mask.row D p hn').minimaxRisk
      let A := common n M q
      2 ≤ t → 4*t^2 ≤ q → 512*t.factorial ≤ q →
      2 * (k + q^4 + 1)^2 * (48*t.factorial)^3 ≤ q^t →
      (∀ p : Mask.Law (F → F), SamePairs p.val U.val →
        1/4 ≤ A ∧ A ≤ R p ∧ R p ≤ A + 2 / (q:ℝ)^2 ∧ R p ≤ 63/64 ∧
          1 - Real.sqrt (1-R p) ≤ A) ∧
      ∀ P : Probe (Mask.Query (F → F) M) ℝ k,
        ∃ p : Mask.Law (F → F), P.run (maskOracle D p hn') = P.run (maskOracle D U hn') ∧
          SamePairs p.val U.val ∧ 1 / (512 * (q:ℝ)^2 * t.factorial) ≤ |R U - R p| := by
  refine ⟨paths_obstruction.1, paths_obstruction.2, ?_⟩
  intro F _ _ _ _ n M t k _ hM hn q D hn' U R A ht hs hb hk
  have hq : 16 ≤ q := le_trans (by norm_num : 16 ≤ 4*2^2)
    (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)) hs)
  exact ⟨fun p hp => common_guarantee hM hn hq p hp, uniform_trace hM hn ht hs hb hk⟩

end
end MinimaxTesting.Agreement
