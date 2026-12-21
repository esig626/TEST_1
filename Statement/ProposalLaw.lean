import Statement
import Statement.PairEstimate

/-! The finite law of an ordered pair and a path, for the proof of sampling
correctness. Its support need not be materialized. -/
set_option autoImplicit false
namespace MinimaxTesting.Prefix.Proposal
noncomputable section
variable {n M C : ℕ}
abbrev Atom (n M C : ℕ) := Pairs M × (Fin n → Fin C)
abbrev count (n M C : ℕ) := Fintype.card (Atom n M C)

def index (n M C : ℕ) : Fin (count n M C) ≃ Atom n M C := (Fintype.equivFin _).symm

variable (P : Proposal n M C)

def atomWeight (a : Atom n M C) := (∏ j, (P.bin a.1).val (a.2 j)) * tilt a.1 (P.z a.1 a.2)
def data (j : Fin (count n M C)) :=
  P.z (index n M C j).1 (index n M C j).2

theorem data_nonneg (j : Fin (count n M C)) (i : Fin M) : 0 ≤ P.data j i :=
  (P.bounds _ _ i).1

theorem expand (f : (Fin M → ℝ) → ℝ) :
    (∑ j, P.atomWeight (index n M C j) * f (P.data j)) = P.evaluate f := by
  rw [show (fun j => P.atomWeight (index n M C j) * f (P.data j)) =
      (fun j => (fun a : Atom n M C => P.atomWeight a * f (P.z a.1 a.2)) (index n M C j)) from rfl]
  rw [(index n M C).sum_comp (fun a : Atom n M C => P.atomWeight a * f (P.z a.1 a.2)),
    Fintype.sum_prod_type]
  simp only [evaluate,atomWeight,pathMean,mul_assoc]

theorem weight_sum : (∑ j, P.atomWeight (index n M C j)) = P.mass := by
  simpa only [mul_one, mass] using P.expand (fun _ => 1)

def weights (h : 0 < P.mass) : Weights (count n M C) where
  val j := P.atomWeight (index n M C j) / P.mass
  nonnegative j := div_nonneg (mul_nonneg
    (Finset.prod_nonneg fun _ _ => (P.bin _).nonnegative _)
    (tilt_bounds _ (P.bounds _ _)).1) h.le
  sum_one := by rw [← Finset.sum_div, weight_sum, div_self h.ne']

theorem expectation (h : 0 < P.mass) (f : (Fin M → ℝ) → ℝ) :
    P.mass * MW.avg (P.weights h) (fun j => f (P.data j)) = P.evaluate f := by
  rw [← P.expand f, MW.avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [weights, ← mul_assoc, mul_div_cancel₀ _ h.ne']

theorem normalized_value (h : 0 < P.mass) (w : Weights M) :
    P.mass * MW.objective (P.weights h) P.data w = P.value w :=
  P.expectation h (Power.normalized w)

end
end MinimaxTesting.Prefix.Proposal
