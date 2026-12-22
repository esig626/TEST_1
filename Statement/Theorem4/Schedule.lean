import Statement.Theorem4.Target
import Mathlib.Analysis.SpecificLimits.Normed

/-! Sizes and probability mass allocations of the three blocks. -/
set_option autoImplicit false
open Filter Topology Real

namespace MinimaxTesting.Theorem4.Schedule

private theorem constant_bounds : (0.36 : ℝ) ≤ exp (-1) ∧ 2.68 ≤ exp 1 := by
  constructor
  · have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ -1/32 + 1)
      (add_one_le_exp (-1/32)) 32
    rw [← exp_natCast_mul, show (32 : ℕ) * (-1/32 : ℝ) = -1 by norm_num] at h
    exact le_trans (by norm_num) h
  · have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/64 + 1)
      (add_one_le_exp (1/64)) 64
    rw [← exp_natCast_mul, show (64 : ℕ) * (1/64 : ℝ) = 1 by norm_num] at h
    exact le_trans (by norm_num) h

private theorem centre_range {n : ℕ} (hn : 1000 ≤ n) :
    (1 - 1 / (n : ℝ))^(n-1) ∈ Set.Icc (0.36 : ℝ) 0.375 := by
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  let r : ℝ := 1 - 1/n
  have hr : (0.999 : ℝ) ≤ r := by
    unfold r
    linarith [(div_le_iff₀ hn0).mpr (show (1 : ℝ) ≤ 0.001 * n by linarith)]
  have hr0 : 0 < r := by linarith
  change r^(n-1) ∈ Set.Icc (0.36 : ℝ) 0.375
  constructor
  · have h : r⁻¹ ≤ exp (1 / ((n : ℝ) - 1)) := by
      have he : r⁻¹ = 1 / ((n : ℝ) - 1) + 1 := by
        unfold r
        rw [show (1 : ℝ) - 1/n = (n-1 : ℝ)/n by field_simp, inv_div]
        field_simp
        ring
      exact he.trans_le (add_one_le_exp _)
    have hp := pow_le_pow_left₀ (inv_pos.mpr hr0).le h (n-1)
    rw [← exp_natCast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      mul_div_cancel₀ _ hn1.ne', inv_pow] at hp
    apply constant_bounds.1.trans
    rw [exp_neg]
    exact (inv_le_comm₀ (exp_pos _) (pow_pos hr0 _)).mpr hp
  · have h : r ^ n ≤ exp (-1) := by
      have he := pow_le_pow_left₀ hr0.le (one_sub_le_exp_neg (1/(n : ℝ))) n
      rw [← exp_natCast_mul, show (n : ℝ) * -(1/n : ℝ) = -1 by field_simp] at he
      exact he
    have hu : exp (-1) ≤ (0.375 : ℝ) * 0.999 := by
      rw [exp_neg]
      exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by linarith [constant_bounds.2])
    have he : r^(n-1) * r = r^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    apply le_of_mul_le_mul_right _ hr0
    rw [he]
    exact (h.trans hu).trans (mul_le_mul_of_nonneg_left hr (by norm_num))

private theorem small_root {n : ℕ} {y : ℝ} (hl : 1 ≤ y) (hu : y ≤ (1.001 : ℝ)^n) :
    ∃ x ∈ Set.Icc (1 : ℝ) 1.001, x^n = y := by
  have hc : ContinuousOn (fun x : ℝ => x^n) (Set.Icc (1 : ℝ) 1.001) := by fun_prop
  exact intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 1.001) hc
    (show y ∈ Set.Icc ((1 : ℝ)^n) ((1.001 : ℝ)^n) from ⟨by simpa, hu⟩)

private theorem small_poly (b k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (90000 : ℝ) * (1 + (b : ℝ) * ((n : ℝ) + 1)^k) ≤ 1.001^n := by
  let C : ℝ := 180000 * (1 + (b : ℝ))
  have hc : 0 < C := by unfold C; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 1.001)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (one_div_pos.mpr hc)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := hN (n+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one, pow_succ, div_lt_div_iff₀ (by positivity) hc] at h
  have hl : (1 : ℝ) ≤ ((n : ℝ)+1)^k := one_le_pow₀ (by simp)
  have hb := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (zero_le_one.trans hl)
  unfold C at h
  linarith only [hl, hb, h]

private theorem slots {n L m : ℕ} (hn : 1000 ≤ n)
    (hL : (L : ℝ) ≤ (1.001 : ℝ)^n) (hm : (m : ℝ) ≤ 11 * (2 : ℝ)^n) :
    13 + L + m ≤ (5 : ℕ)^n := by
  have h : (25 : ℝ) ≤ (5/2 : ℝ)^n := by
    exact le_trans (by norm_num : (25 : ℝ) ≤ (5/2 : ℝ)^4)
      (pow_le_pow_right₀ (by norm_num) (by omega : 4 ≤ n))
  rw [div_pow, le_div_iff₀ (by positivity)] at h
  have hL' := hL.trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (1.001 : ℝ) ≤ 2) n)
  have h1 : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  exact_mod_cast (show (13 : ℝ) + L + m ≤ 5^n by linarith only [h, hL', h1, hm])

/-- Data needed for a row with eleven first-block leaves, L pivot-block
leaves and m residual leaves. -/
structure Data (n L : ℕ) where
  a : ℝ
  w₁ : ℝ
  w₂ : ℝ
  w₃ : ℝ
  m : ℕ
  hn : 1000 ≤ n
  ha : 0 < a
  threshold : a^n = exp (-((n : ℝ) * log 5 - log n))
  total : a + w₁ + w₂ + w₃ = 1
  first : w₁ ∈ Set.Icc a (1.001 * a)
  second : w₂ ∈ Set.Icc a (1.001 * a)
  third : 0 < w₃
  pow₁ : (w₁ / a)^n = 3
  pow₂ : (w₂ / a)^n = (L : ℝ) / 10
  pow₃ : 3 ≤ (w₃ / a)^n
  hm : 0 < m
  last : (w₃ / a)^n ∈ Set.Icc (0.09 * (m : ℝ)) (0.11 * (m : ℝ))
  count : 13 + L + m ≤ (5 : ℕ)^n
  centre : (1 - 1 / (n : ℝ))^(n-1) ∈ Set.Icc (0.36 : ℝ) 0.375

private theorem make_data {n L : ℕ} (hn : 1000 ≤ n)
    (hnp : (n : ℝ) ≤ (1.001 : ℝ)^n)
    (hL : (L : ℝ) ≤ (1.001 : ℝ)^n) (hL' : 90000 ≤ L) :
    Nonempty (Data n L) := by
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : (90000 : ℝ) ≤ L := by exact_mod_cast hL'
  obtain ⟨x, ⟨hx, hx'⟩, hxpow⟩ := small_root (by linarith : (1 : ℝ) ≤ n) hnp
  obtain ⟨u, ⟨hu, hu'⟩, hupow⟩ := small_root (by norm_num : (1 : ℝ) ≤ 3)
    (show (3 : ℝ) ≤ 1.001^n by linarith)
  obtain ⟨v, ⟨hv, hv'⟩, hvpow⟩ := small_root (by linarith : (1 : ℝ) ≤ L/10)
    (show (L : ℝ)/10 ≤ 1.001^n by linarith)
  let a := x / 5
  have ha : (0 : ℝ) < a := by unfold a; linarith
  have hthr : a^n = exp (-((n : ℝ) * log 5 - log n)) := by
    unfold a
    rw [div_pow, hxpow, neg_sub, exp_sub, exp_log hn0, exp_natCast_mul, exp_log (by norm_num)]
  have hs (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ 1.001) :
      r*a ∈ Set.Icc a (1.001*a) :=
    ⟨le_mul_of_one_le_left ha.le hr, mul_le_mul_of_nonneg_right hr' ha.le⟩
  have hu1 := hs u hu hu'
  have hv1 := hs v hv hv'
  let w := 1 - a - u*a - v*a
  have ha1 : 0.2 ≤ a := by unfold a; linarith
  have ha2 : a ≤ 0.2002 := by unfold a; linarith
  have hw : (1.5 : ℝ) ≤ w/a := by
    rw [le_div_iff₀ ha]
    unfold w
    linarith only [hu1.2, hv1.2, ha2]
  have hw' : w/a ≤ 2 := by
    rw [div_le_iff₀ ha]
    unfold w
    linarith only [hu1.1, hv1.1, ha1]
  have hw0 : 0 < w := by
    have hw1 := (le_div_iff₀ ha).mp hw
    linarith
  let t := (w/a)^n
  have ht : 3 ≤ t :=
    le_trans (by norm_num : (3 : ℝ) ≤ 1.5^3)
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1.5) (by omega : 3 ≤ n)).trans
        (pow_le_pow_left₀ (by norm_num) hw n))
  have ht' : t ≤ (2 : ℝ)^n := pow_le_pow_left₀ (by positivity) hw' n
  let m := ⌈10*t⌉₊
  have hml : 10*t ≤ m := Nat.le_ceil _
  have hmu : (m : ℝ) < 10*t+1 := Nat.ceil_lt_add_one (by linarith)
  have hm : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have hm' : (m : ℝ) ≤ 11 * 2^n := by linarith only [ht, ht', hmu]
  refine ⟨⟨a, u*a, v*a, w, m, hn, ha, hthr, ?_, hu1, hv1, hw0, ?_, ?_, ht, hm,
    ?_, slots hn hL hm', centre_range hn⟩⟩
  · unfold w
    ring
  · rw [mul_div_cancel_right₀ _ ha.ne', hupow]
  · rw [mul_div_cancel_right₀ _ ha.ne', hvpow]
  · change t ∈ Set.Icc (0.09 * (m : ℝ)) (0.11 * (m : ℝ))
    constructor <;> linarith only [ht, hml, hmu]

/-- Every polynomial query budget fits the required row eventually. -/
theorem eventually_data (b k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Data n (90000 * (1 + b * (n+1)^k))) := by
  filter_upwards [eventually_ge_atTop 1000, small_poly b k, small_poly 1 1]
    with n hn hL hnp
  norm_num at hnp
  refine make_data hn (by linarith) ?_ ?_
  · push_cast
    exact hL
  · omega

end MinimaxTesting.Theorem4.Schedule

