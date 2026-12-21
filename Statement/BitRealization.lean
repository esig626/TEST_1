import Statement
import Statement.OutputCell
import Statement.Tapes

/-! Build an adaptive finite tape tree directly from each row certificate.
Zero branches have arbitrary dummy leaves and are never selected. -/
set_option autoImplicit false
open scoped Classical
namespace MinimaxTesting.Cap
open Tapes Counts
noncomputable section

def Realizes (R B H : ℕ) (F : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ t : Tapes.Tree ℝ B H, ∀ g, t.capped R g = F g

theorem realize_row {α : Type} {S : Finset α} {D B H R : ℕ}
    {f p : α → ℝ} {x : ℝ} (hr : IntegerRow S D B f x p)
    (hx : 0 < x) (L : α → (ℝ → ℝ) → ℝ)
    (hL : ∀ i ∈ S, 0 < p i → Realizes R B H (L i)) :
    Realizes R B (H+1) (fun g => retain R D x * ∑ i ∈ S, p i * L i g) := by
  let C := Fintype.card ↥S
  let e : Fin C ≃ ↥S := (Fintype.equivFin ↥S).symm
  let w := fun j => ⌊(D:ℝ) * f (e j)⌋₊
  let T := ⌊(D:ℝ) * x⌋₊
  let q := Random.accumulated w
  have ht := tape_row hr hx e R
  have hq : Random.IsPrefix w q := ht.2.2.2.2.1
  obtain ⟨he,hprob⟩ := ht.2.2.2.2.2 q hq
  have hpos : 0 < q C := he.symm ▸ ht.1
  let a : Row B C := ⟨w,q,Nat.clog 2 T,hq,hpos,ht.2.1⟩
  have hp (i : α) : 0 ≤ p i := by
    obtain ⟨_,_,_,_,_,_,hh⟩ := hr
    rw [← hh]
    positivity
  have hchild (j : Fin C) : ∃ t : Tapes.Tree ℝ B H, ∀ g,
      p (e j) * t.capped R g = p (e j) * L (e j) g := by
    rcases (hp (e j)).eq_or_lt with hz|h
    · exact ⟨.tip 0,fun g => by rw [← hz,zero_mul,zero_mul]⟩
    obtain ⟨t,ht⟩ := hL (e j) (e j).property h
    exact ⟨t,fun g => by rw [ht]⟩
  choose t hc using hchild
  refine ⟨.node a t, ?_⟩
  intro g
  have hsum := e.sum_comp (fun i : ↥S => p i * L i g)
  have hsum := hsum.trans (Finset.sum_attach S (fun i => p i * L i g))
  dsimp only
  rw [Tapes.Tree.capped,← hsum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Random.subLaw C q (Nat.clog 2 T) R j * (t j).capped R g = _
  rw [← hprob j,mul_assoc,hc]

end
end MinimaxTesting.Cap
