import Statement
import Statement.WorkPool

/-! Decode the sampled word using integers only. The denominator is shared
by all coordinates and independent of the sampled word. -/
set_option autoImplicit false
namespace MinimaxTesting.Work
open MinimaxTesting.Convolution Counts
open Prefix (Proposal Pairs Code)

variable {n M d J : ℕ}

def component (J M : ℕ) (k : Fin (d+2)) :=
  if k.val = 0 then 0 else
    let a := k.val-1
    M * (J^a * (J+1)^(d-a))

def vector (J : ℕ) (e : Pairs M → Code M d) (x : Data M d n) : Vector ℕ M :=
  Vector.ofFn fun i => ∏ j, component J M (e x.1 (x.2 j) i)

theorem component_eq (hj : 0 < J) (k : Fin (d+2)) :
    (component J M k:ℝ) = ((J+1:ℕ):ℝ)^d * Prefix.level (Power.ratio J) M k := by
  unfold component Prefix.level
  split
  · simp
  · have h : k.val-1 ≤ d := by omega
    dsimp only
    rw [Nat.cast_mul,power_eq hj h]
    ring

theorem vector_eq (P : Proposal n M ((d+2)^M)) (e : Pairs M → Code M d)
    (hj : 0 < J) (hz : Decodes P e (Power.ratio J)) (x : Data M d n) (i : Fin M) :
    ((vector J e x).get i:ℝ) = (((J+1)^(n*d):ℕ):ℝ) * interpret P x i ∧
    (vector J e x).get i ≤ (J+1)^(n*d)*M^n := by
  have hx : ((vector J e x).get i:ℝ) = (((J+1)^(n*d):ℕ):ℝ) * interpret P x i := by
    unfold interpret
    rw [hz]
    change ((vector J e x)[i.val]:ℝ) = _
    simp only [vector,Vector.getElem_ofFn,Fin.eta,Nat.cast_prod,
      component_eq hj,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,← pow_mul,Nat.cast_pow,Nat.mul_comm d n,Prefix.decode]
  refine ⟨hx,?_⟩
  have hu := (Prefix.vector_bounds (Power.grid_budget hj n 0).1 (e x.1) x.2 i).2
  have hi : interpret P x i ≤ (M:ℝ)^n := by unfold interpret; rw [hz]; exact hu
  exact_mod_cast hx.trans_le (mul_le_mul_of_nonneg_left hi (by positivity))

end MinimaxTesting.Work
