import Statement
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite agreement counts with prescribed binomial moments. -/

set_option autoImplicit false
open Finset
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Probability that the count is zero. -/
def zeroMass (p : Ω → ℝ) (K : Ω → ℕ) : ℝ := ∑ x, if K x = 0 then p x else 0

/-- Binomial moments for q independent positions, each matching with probability 1/q. -/
def term (q j : ℕ) : ℝ := (q.choose j : ℝ) / (q : ℝ) ^ j

/-- The first t terms of the inclusion-exclusion sum for no matching position. -/
def partialMass (q t : ℕ) : ℝ := ∑ j ∈ range t, (-1 : ℝ) ^ j * term q j

/-- The assumption at j = 0 already gives normalization. -/
def Matches (p : Ω → ℝ) (K : Ω → ℕ) (q t : ℕ) : Prop :=
  ∀ j ≤ t, (∑ x, p x * ((K x).choose j : ℝ)) = term q j

private def residual (k m : ℕ) : ℝ :=
  if k = 0 then 0 else ((k - 1).choose m : ℝ)

private theorem truncation (k m : ℕ) :
    (if k = 0 then (1 : ℝ) else 0) =
    (∑ j ∈ range (m+1), (-1 : ℝ) ^ j * (k.choose j : ℝ)) +
      (-1 : ℝ) ^ (m+1) * residual k m := by
  cases k with
  | zero =>
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [residual]
    · intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      simp
  | succ k =>
    have he := congrArg (Int.cast : ℤ → ℝ)
      (Int.alternating_sum_range_choose_eq_choose (n := k) (m := m))
    push_cast at he
    simp only [he, residual, Nat.add_one_ne_zero,
      ite_false, Nat.add_sub_cancel, pow_succ]
    ring

private theorem mass_expansion {p : Ω → ℝ} {K : Ω → ℕ} {q m : ℕ}
    (hm : Matches p K q m) :
    zeroMass p K = partialMass q (m+1) +
      (-1 : ℝ) ^ (m+1) * ∑ x, p x * residual (K x) m := by
  have h x : (if K x = 0 then p x else 0) =
      (∑ j ∈ range (m+1), (-1 : ℝ) ^ j * (p x * ((K x).choose j : ℝ))) +
      (-1 : ℝ) ^ (m+1) * (p x * residual (K x) m) := by
    have he := congrArg (fun y => p x * y) (truncation (K x) m)
    simp only [mul_ite, mul_one, mul_zero, mul_add, mul_sum, mul_left_comm (p x)] at he
    exact he
  unfold zeroMass partialMass
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, hm j (mem_range_succ_iff.mp hj)]

private theorem mass_full {p : Ω → ℝ} {K : Ω → ℕ} {q t : ℕ}
    (htq : t ≤ q) (hm : Matches p K q t)
    (hs : ∀ x, p x ≠ 0 → K x < t ∨ K x = q) :
    (∑ x, if K x = q then p x else 0) = 1 / (q : ℝ) ^ t := by
  have hpos : 0 < (q.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htq
  apply mul_right_cancel₀ hpos.ne'
  rw [sum_mul, one_div, mul_comm _ (q.choose t : ℝ), ← div_eq_mul_inv]
  change _ = term q t
  rw [← hm t le_rfl]
  refine sum_congr rfl fun x _ => ?_
  by_cases hp : p x = 0
  · simp [hp]
  rcases hs x hp with hk | hk
  · simp [Nat.choose_eq_zero_of_lt hk, (hk.trans_le htq).ne]
  · simp [hk]

/-- The top moment and the support restriction force the collision mass. The no-match
probability differs from its inclusion-exclusion truncation only by that atom. -/
theorem mass_formula {p : Ω → ℝ} {K : Ω → ℕ} {q t : ℕ}
    (ht : 0 < t) (htq : t ≤ q) (hm : Matches p K q t)
    (hs : ∀ x, p x ≠ 0 → K x < t ∨ K x = q) :
    (∑ x, if K x = q then p x else 0) = 1 / (q : ℝ) ^ t ∧
    zeroMass p K = partialMass q t +
      (-1 : ℝ) ^ t * (((q-1).choose (t-1) : ℝ) / (q : ℝ) ^ t) := by
  have hf := mass_full htq hm hs
  refine ⟨hf, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [mass_expansion (m := m) (fun j hj => hm j (by omega)), Nat.succ_sub_one]
  have he : (∑ x, p x * residual (K x) m) =
      (∑ x, if K x = q then p x else 0) * ((q-1).choose m : ℝ) := by
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases hp : p x = 0
    · simp [hp]
    rcases hs x hp with hk | hk
    · by_cases hz : K x = 0
      · simp [residual, hz, (ht.trans_le htq).ne]
      · simp [residual, hz, Nat.choose_eq_zero_of_lt (show K x - 1 < m by omega),
          (hk.trans_le htq).ne]
    · simp [hk, residual, (ht.trans_le htq).ne']
  rw [he, hf, one_div, mul_comm _ ((q-1).choose m : ℝ), ← div_eq_mul_inv]

private theorem term_bounds {q t : ℕ} (ht : 2 ≤ t) (hq : 4 * t ^ 2 ≤ q) :
    3 / 4 / (t.factorial : ℝ) ≤ term q t ∧ term q t ≤ 1 / (t.factorial : ℝ) ∧
    term q (t+1) ≤ term q t / 3 ∧
    ((q-1).choose (t-1) : ℝ) / (q : ℝ) ^ t ≤ term q t / 4 := by
  have h4 : 4 * t ≤ q := by nlinarith
  have htq : t ≤ q := by omega
  have hqpos : 0 < q := by omega
  have hp : (0 : ℝ) < q := by positivity
  have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have hdesc : term q t * t.factorial = (q.descFactorial t : ℝ) / (q : ℝ) ^ t := by
    rw [term, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      div_mul_eq_mul_div, mul_comm]
  refine ⟨(div_le_iff₀ hf).mpr ?_, (le_div_iff₀ hf).mpr ?_, ?_, ?_⟩
  · rw [hdesc]
    have htq' : (t : ℝ) ≤ q := by exact_mod_cast htq
    have hbern : -2 ≤ -((t : ℝ) / q) := by
      linarith [div_le_one_of_le₀ htq' hp.le]
    calc
      (3 : ℝ) / 4 ≤ 1 + (t : ℝ) * -((t : ℝ) / q) := by
        have hu : (4 : ℝ) * t ^ 2 ≤ q := by exact_mod_cast hq
        field_simp
        linarith
      _ ≤ (1 + -((t : ℝ) / q)) ^ t := one_add_mul_le_pow hbern t
      _ = ((q - t : ℕ) : ℝ) ^ t / (q : ℝ) ^ t := by
        rw [Nat.cast_sub htq, ← div_pow, sub_div, div_self hp.ne', sub_eq_add_neg]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ q) t) t).trans
          (Nat.pow_sub_le_descFactorial q t)
  · rw [hdesc, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.descFactorial_le_pow q t
  · rw [term, term, pow_succ]
    have hu : q.choose (t + 1) * 3 ≤ q.choose t * q :=
      calc
        _ ≤ q.choose (t + 1) * (t + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = q.choose t * (q - t) := Nat.choose_succ_right_eq q t
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hu' : (q.choose (t + 1) : ℝ) * 3 ≤ q.choose t * (q : ℝ) := by exact_mod_cast hu
    field_simp
    simpa [mul_comm] using hu'
  · rw [term]
    have hu : q * (q-1).choose (t-1) = q.choose t * t := by
      simpa [Nat.sub_add_cancel (show 1 ≤ q by omega),
        Nat.sub_add_cancel (show 1 ≤ t by omega)] using Nat.add_one_mul_choose_eq (q-1) (t-1)
    have hu' : (q : ℝ) * (q-1).choose (t-1) = (q.choose t : ℝ) * t := by exact_mod_cast hu
    have h4' : (4 : ℝ) * t ≤ q := by exact_mod_cast h4
    field_simp
    apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_le_mul_of_nonneg_left h4' (Nat.cast_nonneg (α := ℝ) (q.choose t))]

private theorem partial_succ (q t : ℕ) :
    partialMass q (t+1) = partialMass q t + (-1 : ℝ)^t * term q t := by
  exact sum_range_succ _ _

private theorem signed_bound {p : Ω → ℝ} {K : Ω → ℕ} {q t : ℕ}
    (hp : ∀ x, 0 ≤ p x) (hm : Matches p K q (t+1)) :
    term q t - term q (t+1) ≤ (-1 : ℝ)^t * (zeroMass p K - partialMass q t) ∧
    (-1 : ℝ)^t * (zeroMass p K - partialMass q t) ≤ term q t := by
  have hn (m : ℕ) : 0 ≤ ∑ x, p x * residual (K x) m := by
    refine sum_nonneg fun x _ => mul_nonneg (hp x) ?_
    unfold residual
    split <;> positivity
  have hsign : (-1 : ℝ)^t * (-1 : ℝ)^t = 1 := by rw [← mul_pow]; simp
  constructor
  · rw [mass_expansion hm, partial_succ q (t+1), partial_succ q t,
      pow_succ _ (t+1), pow_succ _ t]
    linear_combination hn (t+1) -
      (term q t - term q (t+1) + ∑ x, p x * residual (K x) (t+1)) * hsign
  · have hm' : Matches p K q t := fun j hj => hm j (by omega)
    rw [mass_expansion hm', partial_succ q t, pow_succ _ t]
    linear_combination hn t +
      (term q t - ∑ x, p x * residual (K x) t) * hsign

variable {Ψ : Type*} [Fintype Ψ]

/-- Finite separation for a count supported below t and at q, versus any nonnegative
reference with one additional matching moment, in particular the binomial count. -/
theorem count_separation {p : Ω → ℝ} {K : Ω → ℕ} {u : Ψ → ℝ} {J : Ψ → ℕ}
    {q t : ℕ} (ht : 2 ≤ t) (hq : 4 * t ^ 2 ≤ q)
    (hm : Matches p K q t) (hs : ∀ x, p x ≠ 0 → K x < t ∨ K x = q)
    (hu : ∀ x, 0 ≤ u x) (hr : Matches u J q (t+1)) :
    1 / (4 * (t.factorial : ℝ)) ≤ |zeroMass u J - zeroMass p K| ∧
    |zeroMass u J - zeroMass p K| ≤ 1 / (t.factorial : ℝ) := by
  obtain ⟨hlo, hhi, hnext, hcorr⟩ := term_bounds ht hq
  obtain ⟨l, r⟩ := signed_bound hu hr
  have hf := (mass_formula (show 0 < t by omega) (by nlinarith : t ≤ q) hm hs).2
  have he : (-1 : ℝ)^t * (zeroMass u J - zeroMass p K) =
      (-1 : ℝ)^t * (zeroMass u J - partialMass q t) -
        ((q-1).choose (t-1) : ℝ) / (q : ℝ) ^ t := by
    rw [hf, ← sub_sub, mul_sub, ← mul_assoc, ← mul_pow]
    simp
  have hn : 0 ≤ ((q-1).choose (t-1) : ℝ) / (q : ℝ) ^ t := by positivity
  have hpos : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hlow : 1 / (4 * (t.factorial : ℝ)) ≤ (-1 : ℝ)^t * (zeroMass u J - zeroMass p K) := by
    rw [he, ← div_div]
    apply le_trans (b := term q t / 3) _ (by linarith)
    rw [div_le_iff₀ hpos] at hlo ⊢
    linarith
  have hsign : |zeroMass u J - zeroMass p K| =
      (-1 : ℝ)^t * (zeroMass u J - zeroMass p K) := by
    have hn' := abs_of_nonneg (le_trans (by positivity) hlow)
    simpa [abs_mul] using hn'
  rw [hsign]
  exact ⟨hlow, by linarith⟩

end
end MinimaxTesting.Agreement
