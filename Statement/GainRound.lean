import Statement
import Statement.GainTest

/-! Finite rounding before applying the smoothing map to the supporting gain. -/
set_option autoImplicit false
namespace MinimaxTesting.MW
noncomputable section

variable {M Q : ℕ}

theorem resolution (hQ : 0 < Q) : (1 : ℝ) / Q ∈ Set.Ioc (0 : ℝ) 1 := by
  have h : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  exact ⟨by positivity, (div_le_one (by positivity)).mpr h⟩

/-- Real extension of the integer rounding procedure. -/
def tick (M Q : ℕ) (r : ℝ) : ℕ :=
  Nat.findGreatest (fun k => (k : ℝ) / Q ≤ r) (M * Q^2)

theorem tick_bounds (hQ : 0 < Q) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (M / (1 / Q))) :
    (tick M Q r : ℝ) / Q ≤ r ∧ r ≤ (tick M Q r : ℝ) / Q + 1 / Q := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h0 : (↑(0 : ℕ) : ℝ) / Q ≤ r := by simpa using hr.1
  refine ⟨Nat.findGreatest_spec (P := fun k => (k : ℝ) / Q ≤ r) (Nat.zero_le (M * Q^2)) h0, ?_⟩
  rw [← add_div, ← Nat.cast_succ]
  by_contra! h
  have hk : tick M Q r + 1 ≤ M * Q^2 := by
    have h' := (div_lt_iff₀ hq).mp (h.trans_le hr.2)
    rw [one_div, div_inv_eq_mul, mul_assoc, ← sq] at h'
    exact_mod_cast h'.le
  exact (Nat.not_succ_le_self (tick M Q r)) (Nat.le_findGreatest (P := fun k => (k : ℝ) / Q ≤ r) hk h.le)

def rawGrid (hM : 0 < M) (hQ : 0 < Q) (w : Weights M) (z : Fin M → ℝ) (i : Fin M) : ℝ :=
  (tick M Q (Power.gain (smooth hM (resolution hQ) w) z i) : ℝ) / Q

def roundGain (hM : 0 < M) (hQ : 0 < Q) (w : Weights M) (z : Fin M → ℝ) : Fin M → ℝ :=
  pull (1 / Q) (rawGrid hM hQ w z)

theorem pull_mono {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    {r s : Fin M → ℝ} (h : ∀ i, r i ≤ s i) (i : Fin M) :
    pull η r i ≤ pull η s i :=
  add_le_add (mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr hη.2))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j)
      (div_nonneg hη.1.le (Nat.cast_nonneg M)))

theorem pull_shift (hM : 0 < M) (η : ℝ) (r : Fin M → ℝ) (b : ℝ) (i : Fin M) :
    pull η (fun j => r j + b) i = pull η r i + b := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [pull, pull, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_add (η / M), ← mul_assoc (η / M) _ b, div_mul_cancel₀ _ hm]
  ring

theorem roundGain_nonneg (hM : 0 < M) (hQ : 0 < Q) (w : Weights M)
    (z : Fin M → ℝ) (i : Fin M) : 0 ≤ roundGain hM hQ w z i := by
  have h : ∀ j, 0 ≤ rawGrid hM hQ w z j := fun _ => by unfold rawGrid; positivity
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (resolution hQ).2) (h i))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => h j))

theorem roundGain_bounds (hM : 0 < M) (hQ : 0 < Q) (w : Weights M)
    (z : Fin M → ℝ) (hz : ∀ j, 0 ≤ z j) (i : Fin M) :
    let g := pull (1 / Q) (Power.gain (smooth hM (resolution hQ) w) z)
    roundGain hM hQ w z i ≤ g i ∧ g i ≤ roundGain hM hQ w z i + 1 / Q := by
  have h (j : Fin M) := tick_bounds hQ (raw_bounds hM (resolution hQ) w hz j)
  exact ⟨pull_mono (resolution hQ) (fun j => (h j).1) i,
    (pull_mono (resolution hQ) (fun j => (h j).2) i).trans_eq
      (pull_shift hM (1 / Q) (rawGrid hM hQ w z) (1 / Q) i)⟩

theorem roundGain_le (hM : 0 < M) (hQ : 0 < Q) (w : Weights M)
    (z : Fin M → ℝ) (hz : ∀ j, 0 ≤ z j) (i : Fin M) :
    roundGain hM hQ w z i ≤ M / ((1 : ℝ) / Q) :=
  (roundGain_bounds hM hQ w z hz i).1.trans ((mix_support hM (resolution hQ) w hz).1 i).2

theorem roundGain_error (hM : 0 < M) (hQ : 0 < Q) (w : Weights M)
    (z : Fin M → ℝ) (hz : ∀ j, 0 ≤ z j) (i : Fin M) :
    |roundGain hM hQ w z i - pull (1 / Q) (Power.gain (smooth hM (resolution hQ) w) z) i| ≤
      1 / Q := by
  obtain ⟨hl, hu⟩ := roundGain_bounds hM hQ w z hz i
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

end
end MinimaxTesting.MW
