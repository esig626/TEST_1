import Statement
import Statement.CountsTerminal
import Statement.ConvolutionProposal

/-! Integer weights of all ordered pairs and their combined proposal mass. -/
set_option autoImplicit false
namespace MinimaxTesting.Counts
open MinimaxTesting.Convolution
open Prefix (Pairs Proposal)
noncomputable section

variable {D J M n d : ℕ}
variable (P : Proposal n M ((d+2)^M)) (e : Pairs M → Prefix.Code M d)

theorem pair_scaled (hP : ∀ p : Pairs M, p.1 ≠ p.2 → ∀ i, Scaled D ((P.bin p).val i))
    (hJ : 0 < J) (p : Pairs M) :
    Scaled (2 * terminalDenom D J n d) (pairWeight P e (Power.ratio J) p) := by
  rw [pairWeight]
  split
  · exact Scaled.zero _
  · next hp =>
      obtain ⟨k,hk⟩ := total_scaled (grouped_scaled (hP p hp) (pair (e p) p.1 p.2)) hJ M n
      exact ⟨k, by rw [hk, Nat.cast_mul, Nat.cast_ofNat]; ring⟩

theorem pair_le {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (p : Pairs M) :
    pairWeight P e β p ≤ (M:ℝ)^n := by
  rw [pairWeight]
  split
  · positivity
  · exact (half_le_self (choose_law (grouped_nonneg _ _) hβ.1 (Nat.cast_nonneg _) n).1).trans
      (total_le _ _ hβ M n)

theorem mass_scaled (hP : ∀ p : Pairs M, p.1 ≠ p.2 → ∀ i, Scaled D ((P.bin p).val i))
    (hJ : 0 < J) (hz : Decodes P e (Power.ratio J)) :
    Scaled (2 * terminalDenom D J n d) P.mass := by
  rw [← pooled_mass P e (Power.grid_budget hJ n 0).1 hz]
  exact Scaled.sum _ (pair_scaled P e hP hJ)

theorem mass_le {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (hz : Decodes P e β) :
    P.mass ≤ (M:ℝ)^(n+2) := by
  rw [← pooled_mass P e hβ hz]
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun p _ => pair_le P e hβ p) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,pow_add,sq,mul_comm]

end
end MinimaxTesting.Counts
