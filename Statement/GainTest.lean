import Statement
import Statement.NormalizedOptimization
import Statement.PowerTransform

/-! Testing a gain against a threshold by integer powers. -/
set_option autoImplicit false

namespace MinimaxTesting
noncomputable section
variable {M : ℕ}

namespace Power

/-- A comparison using only natural powers. Includes the zero vector. -/
theorem normal_test {p : ℕ} (hp : 1 < p) {x : Fin M → ℝ} (hx : ∀ i, 0 ≤ x i)
    (i : Fin M) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    a * normal (p : ℝ) x i ≤ b ↔
      0 ≤ b ∧ a ^ p * x i ^ (p * (p - 1)) ≤ b ^ p * (∑ j, x j ^ p) ^ (p - 1) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hn := (normal_bounds hne hp' hx).1 i
  have hd : x i ≤ norm (p : ℝ) x :=
    (Finset.le_sup' x (Finset.mem_univ i)).trans (interpolation hne hp'.le hx).1
  have he : normal (p : ℝ) x i = (x i / norm (p : ℝ) x) ^ (p-1) := by
    rw [normal, ← Real.rpow_natCast, Nat.cast_sub hp.le, Nat.cast_one]
  rcases ((hx i).trans hd).eq_or_lt with h0 | hpos
  · have hi := le_antisymm (hd.trans_eq h0.symm) (hx i)
    have h1 : p - 1 ≠ 0 := by omega
    rw [he, ← h0, div_zero, zero_pow h1, mul_zero, hi, zero_pow (mul_ne_zero
      (Nat.ne_of_gt (by omega)) h1), mul_zero]
    exact ⟨fun hb => ⟨hb, mul_nonneg (pow_nonneg hb _) (pow_nonneg
      (Finset.sum_nonneg fun j _ => pow_nonneg (hx j) _) _)⟩, And.left⟩
  have hs : norm (p : ℝ) x ^ p = ∑ j, x j ^ p := by
    simp only [norm, Real.rpow_natCast]
    exact Real.rpow_inv_natCast_pow (Finset.sum_nonneg fun j _ => pow_nonneg (hx j) _)
      (by omega)
  have hpow : (a * normal (p : ℝ) x i) ^ p * (∑ j, x j ^ p) ^ (p-1) =
      a ^ p * x i ^ (p * (p-1)) := by
    rw [he, ← hs, mul_pow, mul_assoc, ← pow_mul, mul_comm (p-1) p,
      div_pow, ← pow_mul, div_mul_cancel₀ _ (pow_ne_zero _ hpos.ne')]
  have h : 0 ≤ a * normal (p : ℝ) x i := mul_nonneg ha hn.1
  have hS : 0 < (∑ j, x j ^ p) ^ (p-1) := by rw [← hs]; positivity
  rw [← hpow, mul_le_mul_iff_left₀ hS]
  exact ⟨fun hl => ⟨h.trans hl, pow_le_pow_left₀ h hl p⟩, fun ⟨hb, hl⟩ =>
    (pow_le_pow_iff_left₀ h hb (by omega : p ≠ 0)).mp hl⟩

/-- The denominator of the input coordinates can be cleared before testing. -/
theorem normal_scale {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s)
    {x : Fin M → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin M) :
    normal (p : ℝ) (fun j => s * x j) i = normal (p : ℝ) x i := by
  rw [normal, normal, ← norm_scale hp hs.le hx, mul_div_mul_left _ _ hs.ne']

theorem gain_test (w : Weights M) {z : Fin M → ℝ} (hz : ∀ i, 0 ≤ z i)
    (i : Fin M) (t : ℝ) :
    let p := M + 2
    let x := fun j => w.val j * z j
    let b := z i - t * pairMass z
    t ≤ gain w z i ↔
      if pairMass z = 0 then t ≤ 0 else
        0 ≤ b ∧ z i ^ p * x i ^ (p * (p-1)) ≤ b ^ p * (∑ j, x j ^ p) ^ (p-1) := by
  intro p x b
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have h := deficit_bounds w hz hne
  split
  · rename_i h0
    simp [gain, h0]
  · rename_i h0
    have hH : 0 < pairMass z := lt_of_le_of_ne (h.1.trans h.2) (Ne.symm h0)
    have hx : ∀ j, 0 ≤ x j := fun j => mul_nonneg (w.nonnegative j) (hz j)
    rw [← normal_test (p := p) (by unfold p; omega) hx i (hz i) b]
    have he : (p : ℝ) = (M : ℝ) + 2 := by simp [p]
    rw [he]
    change t ≤ (z i - z i * normal ((M : ℝ) + 2) x i) / pairMass z ↔ _
    rw [le_div_iff₀ hH, le_sub_comm]

end Power

namespace MW

/-- The bound for the raw coefficients holds at every smoothed weight. -/
theorem raw_bounds (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (w : Weights M) {z : Fin M → ℝ} (hz : ∀ i, 0 ≤ z i) (i : Fin M) :
    Power.gain (smooth hM hη w) z i ∈ Set.Icc (0 : ℝ) (M / η) := by
  let u := smooth hM hη w
  let r := Power.gain u z
  have hn : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨hr, he, _⟩ := Power.gain_support hn u hz
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have ha : (η / M) * r i ≤ 1 :=
    calc
      _ ≤ u.val i * r i := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hη.2) (w.nonnegative i))) (hr i)
      _ ≤ avg u r := Finset.single_le_sum (f := fun j => u.val j * r j)
        (fun j _ => mul_nonneg (u.nonnegative j) (hr j)) (Finset.mem_univ i)
      _ ≤ 1 := he.le.trans (Power.normalize u hz hn).1.2
  rw [div_mul_eq_mul_div, div_le_iff₀ hm, one_mul, mul_comm] at ha
  exact ⟨hr i, (le_div_iff₀ hη.1).mpr ha⟩

end MW
end
end MinimaxTesting
