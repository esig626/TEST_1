import Statement
import Statement.PrefixProduct
import Statement.OnlineTransfer

/-! Errors from separately approximating the bin law in each pair order. -/
set_option autoImplicit false
namespace MinimaxTesting.Prefix
noncomputable section
variable {M C n : ℕ}

abbrev Pairs (M : ℕ) := Fin M × Fin M

def tilt (p : Pairs M) (v : Fin M → ℝ) : ℝ :=
  if p.1 = p.2 then 0 else min (v p.1) (v p.2) / 2

theorem tilt_sum (v : Fin M → ℝ) : ∑ p : Pairs M, tilt p v = Power.pairMass v := by
  rw [Fintype.sum_prod_type, Power.pairMass,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [tilt,ite_true,add_zero,Finset.sum_div]
  exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1.symm]

theorem tilt_bounds {B : ℝ} (p : Pairs M) {v : Fin M → ℝ} (hv : ∀ i,
    v i ∈ Set.Icc (0 : ℝ) B) : tilt p v ∈ Set.Icc (0 : ℝ) B := by
  have h := hv p.1
  have h0 := h.1.trans h.2
  unfold tilt
  split
  · exact ⟨le_rfl,h0⟩
  · exact ⟨div_nonneg (le_min h.1 (hv p.2).1) (by norm_num),
      (half_le_self (le_min h.1 (hv p.2).1)).trans ((min_le_left _ _).trans h.2)⟩

/-- A pair-dependent distribution on bins, with a decoder for a history of n bins. -/
structure Proposal (n M C : ℕ) where
  bin : Pairs M → Weights C
  z : Pairs M → (Fin n → Fin C) → Fin M → ℝ
  bounds : ∀ p x i, z p x i ∈ Set.Icc (0 : ℝ) ((M:ℝ)^n)

namespace Proposal
variable (P : Proposal n M C)

def evaluate (f : (Fin M → ℝ) → ℝ) : ℝ :=
  ∑ p, pathMean (P.bin p) n (fun x => tilt p (P.z p x) * f (P.z p x))

def mass : ℝ := P.evaluate (fun _ => 1)

def value (v : Weights M) : ℝ := P.evaluate (Power.normalized v)

/-- The baseline identity can be used pointwise at a fixed choice of weights.
All pairs compare to the same reference functional I. -/
theorem evaluate_error (I : ((Fin M → ℝ) → ℝ) → ℝ) (ε : ℝ)
    (hI : ∀ f : (Fin M → ℝ) → ℝ, I (fun v => Power.pairMass v * f v) =
      ∑ p : Pairs M, I (fun v => tilt p v * f v))
    (he : ∀ (p : Pairs M) (g : (Fin M → ℝ) → ℝ),
      (∀ v, (∀ i, v i ∈ Set.Icc (0 : ℝ) ((M:ℝ)^n)) → |g v| ≤ (M:ℝ)^n) →
      |pathMean (P.bin p) n (fun x => g (P.z p x)) - I g| ≤ ε)
    (f : (Fin M → ℝ) → ℝ)
    (hf : ∀ v, (∀ i, v i ∈ Set.Icc (0 : ℝ) ((M:ℝ)^n)) → f v ∈ Set.Icc (0 : ℝ) 1) :
    |P.evaluate f - I (fun v => Power.pairMass v * f v)| ≤ (M:ℝ)^2 * ε := by
  rw [hI, evaluate, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (p : Pairs M) := he p (fun v => tilt p v * f v) (by
    intro v hv
    have ht := tilt_bounds p hv
    have hu := hf v hv
    rw [abs_of_nonneg (mul_nonneg ht.1 hu.1)]
    exact (mul_le_of_le_one_right ht.1 hu.2).trans ht.2)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hb p)
  simpa only [Finset.sum_const,Finset.card_univ,Pairs,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,sq] using h

end Proposal
end
end MinimaxTesting.Prefix
