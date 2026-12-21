import Statement
import Statement.Counts

/-! Produce dyadic answers from one extra bit of absolute accuracy.
The two fixed endpoints require no oracle calls. -/
set_option autoImplicit false
namespace MinimaxTesting.Counts
noncomputable section

def clip (x : ℝ) := min 1 (max 0 x)

/-- Shift zero gives truncation and shift one half gives nearest rounding. -/
def dyadicDigit (s : ℕ) (e x : ℝ) := ⌊(2:ℝ)^s * clip x + e⌋₊

def replies (s C : ℕ) (e : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = C then 1 else (dyadicDigit s e (a j) : ℝ) / 2^s

theorem digit_spec (s : ℕ) {e x f : ℝ} (he : e ∈ Set.Icc (0:ℝ) (1/2))
    (hf : f ∈ Set.Icc (0:ℝ) 1) (h : |x-f| ≤ (1/2:ℝ)^s * e) :
    dyadicDigit s e x ≤ 2^s ∧ |(dyadicDigit s e x : ℝ) / 2^s - f| ≤ (1/2:ℝ)^s := by
  have ht : 0 < (2:ℝ)^s := by positivity
  have hδ : (2:ℝ)^s * (1/2:ℝ)^s = 1 := by rw [← mul_pow]; norm_num
  have hp : clip x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hc : |clip x-f| ≤ |x-f| := by
    unfold clip
    rcases le_total x 0 with hx | hx
    · rw [max_eq_left hx,min_eq_right zero_le_one]
      exact abs_le.mpr ⟨by linarith [neg_le_abs (x-f)], by linarith [hf.1, abs_nonneg (x-f)]⟩
    rw [max_eq_right hx]
    rcases le_total x 1 with hx' | hx'
    · rw [min_eq_right hx']
    rw [min_eq_left hx']
    exact abs_le.mpr ⟨by linarith [hf.2,abs_nonneg (x-f)],by linarith [le_abs_self (x-f)]⟩
  have hy := mul_le_mul_of_nonneg_left (hc.trans h) ht.le
  rw [← mul_assoc, hδ, one_mul, ← abs_of_pos ht, ← abs_mul, mul_sub] at hy
  have h₁ := (abs_le.mp hy).1
  have h₂ := (abs_le.mp hy).2
  have h₃ := Nat.floor_le (add_nonneg (mul_nonneg ht.le hp.1) he.1)
  have h₄ := Nat.lt_floor_add_one ((2:ℝ)^s * clip x + e)
  unfold dyadicDigit
  constructor
  · have hu : (⌊(2:ℝ)^s * clip x + e⌋₊ : ℝ) < (2:ℝ)^s + 1 := by
      linarith [he.2,mul_le_of_le_one_right ht.le hp.2]
    have hnat : ⌊(2:ℝ)^s * clip x + e⌋₊ < (2:ℕ)^s + 1 := by exact_mod_cast hu
    exact Nat.le_of_lt_succ hnat
  · apply (mul_le_mul_iff_right₀ ht).mp
    rw [hδ,← abs_of_pos ht, ← abs_mul, abs_of_pos ht, mul_sub, mul_div_cancel₀ _ ht.ne',abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.2]

theorem replies_spec {C s : ℕ} (w : Weights C) {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) (1/2))
    (a : ℕ → ℝ) (ha : ∀ j, 0 < j → j < C → |a j - Prefix.cdf w j| ≤ (1/2:ℝ)^s * e) :
    Dyadic s C (replies s C e a) ∧ Prefix.close w ((1/2:ℝ)^s) (replies s C e a) := by
  have hzero : Prefix.cdf w 0 = 0 := by simp [Prefix.cdf]
  have hend : Prefix.cdf w C = 1 := by simp [Prefix.cdf,w.sum_one]
  have hC : C ≠ 0 := by
    intro h
    exact zero_ne_one (hzero.symm.trans ((congrArg (Prefix.cdf w) h).symm.trans hend))
  have hr (j : ℕ) (hj : j ≤ C) :
      (∃ A : ℕ, A ≤ 2^s ∧ replies s C e a j = (A:ℝ) / 2^s) ∧
        |replies s C e a j - Prefix.cdf w j| ≤ (1/2:ℝ)^s := by
    by_cases h : j = 0
    · subst j
      exact ⟨⟨0, Nat.zero_le _, by simp [replies]⟩,by simp [replies,hzero]⟩
    by_cases h' : j = C
    · subst j
      refine ⟨⟨2^s,le_rfl,?_⟩, by simp [replies,hC,hend]⟩
      simp [replies,hC]
    have hf : Prefix.cdf w j ∈ Set.Icc (0:ℝ) 1 := by
      refine ⟨Finset.sum_nonneg fun i _ => ?_, (Finset.sum_le_sum (f := fun i : Fin C =>
        if i.val < j then w.val i else 0) (g := w.val) fun i _ => ?_).trans_eq w.sum_one⟩
      · split
        · exact w.nonnegative _
        · exact le_rfl
      · split
        · exact le_rfl
        · exact w.nonnegative _
    have hd := digit_spec s he hf (ha j (Nat.pos_of_ne_zero h) (lt_of_le_of_ne hj h'))
    simp only [replies,h,h',ite_false]
    exact ⟨⟨_,hd.1,rfl⟩,hd.2⟩
  exact ⟨fun j hj => (hr j hj).1,by simp [replies],by simp [replies,hC],
    fun j hj => (hr j hj).2⟩

def Rounding : Prop :=
  ∀ {C : ℕ} (w : Weights C) (s : ℕ),
    (Dyadic s C (replies s C 0 (Prefix.cdf w)) ∧
      Prefix.close w ((1/2:ℝ)^s) (replies s C 0 (Prefix.cdf w))) ∧
    ∀ a : ℕ → ℝ, (∀ j, 0 < j → j < C → |a j - Prefix.cdf w j| ≤ (1/2:ℝ)^(s+1)) →
      Dyadic s C (replies s C (1/2) a) ∧ Prefix.close w ((1/2:ℝ)^s) (replies s C (1/2) a)

theorem rounding : Rounding := by
  intro C w s
  refine ⟨replies_spec w (by norm_num) _ (by simp),fun a ha => replies_spec w (by norm_num) a ?_⟩
  intro j hj hj'
  simpa only [pow_succ] using ha j hj hj'

end
end MinimaxTesting.Counts
