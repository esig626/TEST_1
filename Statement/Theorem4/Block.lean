import Statement.Theorem4.Target

/-! Rigidity of one centre and its labelled leaves under the one-hit constraints. -/
set_option autoImplicit false

namespace MinimaxTesting.Theorem4.Block

/-- The extra total mass, multiplied by the new centre mass, pays for its
squared displacement. Bernoulli's inequality is applied at the reciprocal
ratio so no equality characterisation of AM–GM is needed. -/
private theorem displacement {k : ℕ} {z Z h H : ℝ}
    (hz : 0 < z) (hZ : 0 < Z) (hh : 0 < h)
    (he : z = (k : ℝ) * h) (hp : z ^ k * h ≤ Z ^ k * H) :
    (Z - z) ^ 2 ≤ Z * (Z + H - (z + h)) := by
  have hpow : (z / Z) ^ k * h ≤ H := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hZ k), mul_comm H]
    exact hp
  have hr := div_pos hz hZ
  have hb := one_add_mul_sub_le_pow (show -1 ≤ z / Z by linarith) k
  have hm : h + z * (z / Z - 1) ≤ H := by
    calc
      h + z * (z / Z - 1) = (1 + (k : ℝ) * (z / Z - 1)) * h := by
        rw [show z * (z / Z - 1) = ((k : ℝ) * h) * (z / Z - 1) from
          congrArg (fun x => x * (z / Z - 1)) he]
        ring
      _ ≤ H := (mul_le_mul_of_nonneg_right hb hh.le).trans hpow
  have hmul := mul_le_mul_of_nonneg_left hm hZ.le
  have hcancel : Z * (z * (z / Z)) = z ^ 2 := by
    rw [mul_left_comm, mul_div_cancel₀ _ hZ.ne', sq]
  rw [mul_sub, mul_add, mul_sub, hcancel] at hmul
  nlinarith only [hmul]

/-- If the one-leaf product constraints hold, the block uses at least
its original total mass. At equality all coordinates are unchanged. -/
theorem rigid {ι : Type*} [Fintype ι] {n : ℕ} {w z Z : ℝ} {y Y : ι → ℝ}
    (hn : 2 ≤ n) (hw : 0 < w) (hz : z = w * (1 - 1 / (n : ℝ)))
    (_hy : ∀ j, 0 < y j) (hs : ∑ j, y j = w / (n : ℝ))
    (hZ : 0 ≤ Z) (_hY : ∀ j, 0 ≤ Y j)
    (hprod : ∀ j, z ^ (n - 1) * y j ≤ Z ^ (n - 1) * Y j) :
    w ≤ Z + ∑ j, Y j ∧ (w = Z + ∑ j, Y j → z = Z ∧ y = Y) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : 0 < n - 1 := by omega
  have hh : 0 < ∑ j, y j := hs.symm ▸ div_pos hw hn₀
  have he : z = ((n - 1 : ℕ) : ℝ) * ∑ j, y j := by
    rw [hz, hs, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
  have hz₀ : 0 < z := he.symm ▸ mul_pos (Nat.cast_pos.mpr hk) hh
  have hw' : w = z + ∑ j, y j := by
    rw [hz, hs]
    field_simp
    ring
  have hp : z ^ (n - 1) * ∑ j, y j ≤ Z ^ (n - 1) * ∑ j, Y j := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hprod j
  have hZ₀ : 0 < Z := by
    refine hZ.lt_of_ne ?_
    intro heq
    rw [← heq, zero_pow hk.ne', zero_mul] at hp
    exact (mul_pos (pow_pos hz₀ _) hh).not_ge hp
  have hd := displacement hz₀ hZ₀ hh he hp
  rw [← hw'] at hd
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hd) hZ₀)
  · intro eq
    rw [← eq, sub_self, mul_zero] at hd
    have hsame : z = Z := (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hd (sq_nonneg _)))).symm
    refine ⟨hsame, ?_⟩
    have hle (j : ι) : y j ≤ Y j := by
      have h := hprod j
      rw [← hsame] at h
      exact le_of_mul_le_mul_left h (pow_pos hz₀ _)
    have hsum : ∑ j, y j = ∑ j, Y j := by linarith only [eq, hw', hsame]
    funext j
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum j (Finset.mem_univ j)

end MinimaxTesting.Theorem4.Block
