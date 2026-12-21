import Statement
import Statement.Multiplicative

/-! Oracle optimization with a finite horizon and inexact linear upper supports. -/
set_option autoImplicit false

namespace MinimaxTesting.MW
noncomputable section
variable {M : ℕ}

def estimate (w : ℕ → Weights M) (g : ℕ → Fin M → ℝ) (N : ℕ) : ℝ :=
  (∑ t ∈ Finset.range N, avg (w t) (g t)) / N

/-- A nonnegative gain vector upper bounds a concave objective at all weight
vectors, tightly at the current iterate, up to the stated absolute error. -/
def supports (F : Weights M → ℝ) (w : Weights M) (g : Fin M → ℝ) (τ : ℝ) : Prop :=
  (∀ v, F v ≤ avg v g + τ) ∧ avg w g ≤ F w + τ

theorem estimate_bound (F : Weights M → ℝ) (hF : ∀ v, F v ≤ 1)
    (w : ℕ → Weights M) (g : ℕ → Fin M → ℝ)
    (hg : ∀ t i, 0 ≤ g t i) (α : ℝ) (hα : 0 < α)
    (hi : ∀ i, (w 0).val i = (M : ℝ)⁻¹)
    (hs : ∀ t, w (t+1) = step (w t) (g t) (hg t) α hα)
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ t i, α * g t i ≤ η)
    (N : ℕ) (hN : 0 < N) (hsteps : Real.log M ≤ α * η * N)
    (ha : ∀ t < N, supports F (w t) (g t) η) :
    sSup (Set.range F) - 3 * η ≤ estimate w g N ∧
      estimate w g N ≤ sSup (Set.range F) + η := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hbb : BddAbove (Set.range F) := ⟨1, by rintro _ ⟨v,rfl⟩; exact hF v⟩
  constructor
  · rw [sub_le_iff_le_add]
    apply csSup_le ⟨_,Set.mem_range_self (w 0)⟩
    rintro _ ⟨v,rfl⟩
    have hr := (regret w g hg α hα hi hs hb v N).trans hsteps
    have hl : ∀ t ∈ Finset.range N, F v - 2 * η ≤ (1-η) * avg v (g t) := by
      intro t ht
      have h := (ha t (Finset.mem_range.mp ht)).1 v
      linarith [sq_nonneg η, mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr h) (sub_nonneg.mpr hη.2),
        mul_le_mul_of_nonneg_left (hF v) hη.1]
    have hu := Finset.sum_le_sum hl
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hu
    rw [Finset.sum_sub_distrib,mul_assoc] at hr
    have hr' := le_of_mul_le_mul_left hr hα
    rw [← sub_le_iff_le_add,estimate,le_div_iff₀ hN']
    linarith
  · rw [estimate,div_le_iff₀ hN',mul_comm]
    have h (t : ℕ) (ht : t ∈ Finset.range N) : avg (w t) (g t) ≤ sSup (Set.range F) + η :=
      (ha t (Finset.mem_range.mp ht)).2.trans
        (add_le_add_left (le_csSup hbb (Set.mem_range_self (w t))) η)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum h

end
end MinimaxTesting.MW
