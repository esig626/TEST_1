import Statement
import Statement.ConvolutionPair
import Statement.PairEstimate

/-! Sum the unordered-pair tilt by weighting the two orientations equally.
The supplied law and the ordering may differ between pairs. -/
set_option autoImplicit false
namespace MinimaxTesting.Convolution
open Prefix (Pairs Proposal)
noncomputable section

variable {C M n d : ℕ} {β t : ℝ} {u v : Fin C → ℝ} {c : Fin C → Option (Bin d)}

/-- Restoring the normalizer recovers the unnormalized expectation. A pair
with zero total mass contributes zero for every test function. -/
theorem restore (w : Weights C) (hβ : 0 ≤ β) (ht : 0 ≤ t) (hc : Represents β t u v c)
    (n : ℕ) (f : (Fin n → Fin C) → ℝ) :
    total (grouped w c) β t n * sample w c β t n f =
      Prefix.pathMean w n (fun x => min (∏ j, u (x j)) (∏ j, v (x j)) * f x) := by
  rw [← weighted w ht hc n f, sample, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← mul_assoc,choose]
  by_cases h : total (grouped w c) β t n = 0
  · have h0 (s : State) : 0 ≤ terminal (grouped w c) β t n s :=
      mul_nonneg (table_nonneg (grouped_nonneg w c) _ _) (mul_nonneg (pow_nonneg ht _)
        (le_min (pow_nonneg hβ _) (pow_nonneg hβ _)))
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h0 j)).mp h s hs
    rw [h,zero_mul,he]
  · rw [mul_div_cancel₀ _ h]

variable (P : Proposal n M ((d+2)^M)) (e : Pairs M → Prefix.Code M d)

/-- Pair selection weights, including the factor one half for orientations. -/
def pairWeight (β : ℝ) (p : Pairs M) : ℝ :=
  if p.1 = p.2 then 0 else
    total (grouped (P.bin p) (pair (e p) p.1 p.2)) β M n / 2

def pairSample (β : ℝ) (p : Pairs M) (f : (Fin M → ℝ) → ℝ) : ℝ :=
  sample (P.bin p) (pair (e p) p.1 p.2) β M n (fun x => f (P.z p x))

def Decodes (β : ℝ) : Prop :=
  ∀ p x i, P.z p x i = ∏ j, Prefix.decode β (e p) (x j) i

theorem pooled (hβ : β ∈ Set.Icc (0:ℝ) 1) (hz : Decodes P e β) (f : (Fin M → ℝ) → ℝ) :
    (∑ p, pairWeight P e β p * pairSample P e β p f) = P.evaluate f := by
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 = p.2
  · simp [pairWeight,hp,Prefix.tilt,Prefix.pathMean]
  rw [pairWeight, ite_eq_right hp, div_mul_eq_mul_div, pairSample,
    restore _ hβ.1 (Nat.cast_nonneg _) (represents hβ (e p) p.1 p.2)]
  rw [Prefix.pathMean, Prefix.pathMean, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Prefix.tilt, ite_eq_right hp, hz p x p.1, hz p x p.2]
  ring

theorem pooled_mass (hβ : β ∈ Set.Icc (0:ℝ) 1) (hz : Decodes P e β) :
    (∑ p, pairWeight P e β p) = P.mass := by
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 = p.2
  · simp [pairWeight,hp,Prefix.tilt,Prefix.pathMean]
  rw [pairWeight, ite_eq_right hp,
    total_eq _ (Nat.cast_nonneg _) (represents hβ (e p) p.1 p.2)]
  rw [Prefix.pathMean, Prefix.pathMean, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Prefix.tilt, ite_eq_right hp, hz p x p.1, hz p x p.2]
  ring

theorem pooled_law (hβ : β ∈ Set.Icc (0:ℝ) 1) (hz : Decodes P e β) :
    (∀ p, 0 ≤ pairWeight P e β p) ∧
    (0 < P.mass → ∑ p, pairWeight P e β p / P.mass = 1) ∧
    ∀ f, (∑ p, (pairWeight P e β p / P.mass) * pairSample P e β p f) =
      P.evaluate f / P.mass := by
  refine ⟨?_, ?_, fun f => ?_⟩
  · intro p
    unfold pairWeight
    split
    · exact le_rfl
    · exact div_nonneg (choose_law (grouped_nonneg _ _) hβ.1 (Nat.cast_nonneg _) n).1
        (by norm_num)
  · intro hm
    rw [← Finset.sum_div, pooled_mass P e hβ hz, div_self hm.ne']
  · rw [← pooled P e hβ hz f,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

end
end MinimaxTesting.Convolution
