import Statement.Gap

/-!
The same two arrays agree on their entire scalar mixture table. Every exponential
growth path gives two distinct minimax success exponents. Every linear path has
zero exponent. Formal positivity is included so the real logarithm never hides
a zero success probability in the tail.
-/

set_option autoImplicit false

open Filter Topology
open MinimaxTesting.Realization

namespace MinimaxTesting.Gap

noncomputable section

theorem log_two_vanishes :
    Tendsto (fun n : ℕ => Real.log 2 / n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Rounding up has no effect on the logarithmic growth rate. -/
theorem round_rate {x : ℕ → ℝ} {r : ℝ} (hx : ∀ᶠ n in atTop, 1 ≤ x n)
    (hr : Tendsto (fun n => Real.log (x n) / n) atTop (𝓝 r)) :
    Tendsto (fun n => Real.log (⌈x n⌉₊ : ℝ) / n) atTop (𝓝 r) := by
  have hu : Tendsto (fun n => Real.log 2 / n + Real.log (x n) / n) atTop (𝓝 r) := by
    simpa only [zero_add] using log_two_vanishes.add hr
  refine hr.squeeze' hu ?_ ?_
  · filter_upwards [hx] with n hn
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (zero_lt_one.trans_le hn) (Nat.le_ceil _)) (Nat.cast_nonneg _)
  · filter_upwards [hx] with n hn
    have hp := zero_lt_one.trans_le hn
    have h : (⌈x n⌉₊ : ℝ) ≤ 2 * x n := by linarith [Nat.ceil_lt_add_one hp.le]
    rw [← add_div, ← Real.log_mul (by norm_num) hp.ne']
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (hp.trans_le (Nat.le_ceil _)) h) (Nat.cast_nonneg _)

theorem exponential_rate {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => Real.log (⌈Real.exp (n * γ)⌉₊ : ℝ) / n) atTop (𝓝 γ) := by
  apply round_rate (x := fun n => Real.exp (n * γ))
  · exact .of_forall fun n => Real.one_le_exp (by positivity)
  · apply (tendsto_const_nhds (x := γ)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Real.log_exp, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem linear_rate {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => Real.log (⌈(n : ℝ) * γ⌉₊ : ℝ) / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * γ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hγ
  apply round_rate (x := fun n => n * γ) (ht.eventually (eventually_ge_atTop _))
  have hn : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n : ℕ => Real.log γ / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := hn.add hg
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hpos
  rw [Real.log_mul (by positivity) hγ.ne', add_div]

def mixture (A : Family) (n M : ℕ) : ℝ :=
  if h : 0 < n ∧ 2 ≤ M then (A n M h.1 h.2).mixtureConverse else 0

def exponent (s : ℕ → ℝ) (r : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < s n) ∧ Tendsto (fun n => -Real.log (s n) / n) atTop (𝓝 r)

def limits (A B : Family) (m : ℕ → ℕ) (r : ℝ) : Prop :=
  exponent (fun n => 1 - risk A n (m n)) r ∧
  exponent (fun n => 1 - risk B n (m n)) (r / 2) ∧
  exponent (fun n => 1 - mixture A n (m n)) (r / 2) ∧
  exponent (fun n => 1 - mixture B n (m n)) (r / 2)

theorem path_limits (A B : Family)
    (h : ∀ n M hn hM, Matched (A n M hn hM) (B n M hn hM))
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (r : ℝ)
    (hr : Tendsto (fun n => Real.log (m n) / n) atTop (𝓝 r)) :
    limits A B m r := by
  have hrow : ∀ᶠ n in atTop,
      0 < (m n : ℝ) ∧
      (m n : ℝ)⁻¹ ≤ 1 - risk A n (m n) ∧
      1 - risk A n (m n) ≤ 2 / m n ∧
      1 - risk B n (m n) = (size (m n) : ℝ)⁻¹ ∧
      1 - mixture A n (m n) = (size (m n) : ℝ)⁻¹ ∧
      1 - mixture B n (m n) = (size (m n) : ℝ)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0, hm.eventually (eventually_ge_atTop 2)] with n hn hM
    obtain ⟨he, hab, hlo, hup, _, he'⟩ := h n (m n) hn hM
    simp only [risk, mixture, dite_eq_left (And.intro hn hM)]
    exact ⟨by exact_mod_cast (show 0 < m n by omega), hlo, hup, he', he, hab ▸ he⟩
  have hsize : Tendsto (fun n => Real.log (size (m n)) / n) atTop (𝓝 (r / 2)) := by
    apply round_rate (x := fun n => Real.sqrt (m n))
    · filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
      exact Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    · apply (hr.div_const 2).congr'
      refine .of_forall fun n => ?_
      change Real.log (m n) / n / 2 = Real.log (Real.sqrt (m n)) / n
      rw [Real.log_sqrt (by positivity), div_right_comm]
  have he (s : ℕ → ℝ) (hs : ∀ᶠ n in atTop, s n = (size (m n) : ℝ)⁻¹) :
      exponent s (r / 2) := by
    constructor
    · filter_upwards [hs, hm.eventually (eventually_ge_atTop 2)] with n hs' hn
      have hp : 0 < size (m n) := by have := (size_bounds hn).1; omega
      rw [hs']
      positivity
    · apply hsize.congr'
      filter_upwards [hs] with n hn
      rw [hn, Real.log_inv, neg_neg]
  refine ⟨⟨?_, ?_⟩, he _ (hrow.mono fun _ h => h.2.2.2.1),
    he _ (hrow.mono fun _ h => h.2.2.2.2.1), he _ (hrow.mono fun _ h => h.2.2.2.2.2)⟩
  · exact hrow.mono fun _ h => (inv_pos.mpr h.1).trans_le h.2.1
  · have hl := hr.sub log_two_vanishes
    rw [sub_zero] at hl
    refine hl.squeeze' hr ?_ ?_
    · filter_upwards [hrow] with n hn
      have hlog := Real.log_le_log ((inv_pos.mpr hn.1).trans_le hn.2.1) hn.2.2.1
      rw [Real.log_div (by norm_num) hn.1.ne'] at hlog
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    · filter_upwards [hrow] with n hn
      have hlog := Real.log_le_log (inv_pos.mpr hn.1) hn.2.1
      rw [Real.log_inv] at hlog
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- One fixed pair of arrays for every positive growth rate under both laws. -/
theorem sharp_gap :
    ∃ A B : Family,
      (∀ n M hn hM, Matched (A n M hn hM) (B n M hn hM)) ∧
      (∀ n M, mixture A n M = mixture B n M) ∧
      ∀ γ : ℝ, 0 < γ →
        limits A B (fun n => ⌈Real.exp (n * γ)⌉₊) γ ∧
        limits A B (fun n => ⌈(n : ℝ) * γ⌉₊) 0 := by
  have h (n M : ℕ) (hn : 0 < n) (hM : 2 ≤ M) := matched hn hM
  choose A B hAB using h
  refine ⟨A, B, hAB, ?_, ?_⟩
  · intro n M
    by_cases ht : 0 < n ∧ 2 ≤ M
    · simpa only [mixture, dite_eq_left ht] using (hAB n M ht.1 ht.2).2.1
    · simp [mixture, ht]
  · intro γ hγ
    have ht : Tendsto (fun n : ℕ => (n : ℝ) * γ) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hγ
    exact ⟨path_limits A B hAB _ (tendsto_nat_ceil_atTop.comp
      (Real.tendsto_exp_atTop.comp ht)) _ (exponential_rate hγ),
      path_limits A B hAB _ (tendsto_nat_ceil_atTop.comp ht) _ (linear_rate hγ)⟩

end

end MinimaxTesting.Gap
