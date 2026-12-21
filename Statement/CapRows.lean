import Statement
import Statement.CapBudget
import Statement.CountsRows

/-! Exact unconditioned weights from finite uniform tapes for every positive row. -/
set_option autoImplicit false
namespace MinimaxTesting.Cap
open Random Counts
noncomputable section

theorem tape_row {α : Type} {S : Finset α} {D B C : ℕ}
    {f p : α → ℝ} {x : ℝ} (hr : IntegerRow S D B f x p)
    (hx : 0 < x) (e : Fin C ≃ ↥S) (R : ℕ) :
    let w := fun j => ⌊(D:ℝ) * f (e j)⌋₊
    let T := ⌊(D:ℝ) * x⌋₊
    let b := Nat.clog 2 T
    0 < T ∧ b ≤ B ∧ T ≤ 2^b ∧ 2^b < 2*T ∧ IsPrefix w (accumulated w) ∧
      ∀ q, IsPrefix w q → q C = T ∧
        ∀ j : Fin C, retain R D x * p (e j) = subLaw C q b R j := by
  obtain ⟨a,ha,ht,_,hb,hpos,hp⟩ := hr
  intro w T b
  have hw (j) : w j = a (e j) := by
    unfold w
    rw [← ha, Nat.floor_natCast]
  have he : T = ∑ i ∈ S, a i := by
    unfold T
    rw [← ht,Nat.floor_natCast]
  have ht' : 0 < T := he.symm ▸ hpos.mpr hx
  have hb' : b ≤ B := by unfold b; rw [he]; exact hb
  have hu := Random.width ht'
  refine ⟨ht',hb',hu.1,hu.2,accumulated_spec w,?_⟩
  intro q hq
  have hsum : q C = T := by
    rw [hq.total, he]
    simp_rw [hw]
    rw [e.sum_comp (fun i : ↥S => a i)]
    exact Finset.sum_attach S a
  refine ⟨hsum, fun j => ?_⟩
  have hp' : p (e j) = (w j:ℝ) / q C := by rw [hw,hsum,he,hp]
  rw [hp',retain]
  change keep R T * ((w j:ℝ)/q C) = subLaw C q (Nat.clog 2 T) R j
  rw [← hsum]
  exact kept_weight hq (hsum.symm ▸ ht') R j

end
end MinimaxTesting.Cap
