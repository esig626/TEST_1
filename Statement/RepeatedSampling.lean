import Statement
import Statement.ProposalLaw
import Statement.ConvolutionProposal

/-! Relate the recursively sampled estimator to the flat independent-draw proof. -/
set_option autoImplicit false
open scoped Classical
namespace MinimaxTesting.Prefix
open MinimaxTesting.Convolution
noncomputable section

variable {M n d D : ℕ}

abbrev Draw (M : ℕ) := ((Fin M → ℝ) → ℝ) → ℝ

def run (draw : Draw M) (next : Weights M → (Fin M → ℝ) → Weights M)
    (cost : Weights M → (Fin M → ℝ) → ℝ) (bad : ℝ → Prop) :
    ℕ → Weights M → ℝ → ℝ
  | 0, _, y => if bad y then 1 else 0
  | t+1, w, y => draw fun z => run draw next cost bad t (next w z) (y + cost w z)

theorem run_bound (draw : Draw M) (π : Weights D) (data : Fin D → Fin M → ℝ)
    (hlaw : ∀ f, draw f = MW.avg π (fun i => f (data i)))
    (next : Weights M → (Fin M → ℝ) → Weights M) (cost : Weights M → (Fin M → ℝ) → ℝ)
    (bad : ℝ → Prop) (l u : ℝ) (hs : ∀ y ∈ Set.Icc l u, ¬bad y)
    (N : ℕ) (w : Weights M) (y : ℝ) :
    run draw next cost bad N w y ≤
      MW.failure π (fun v j => next v (data j)) (fun v j => cost v (data j)) l u N w y := by
  induction N generalizing w y with
  | zero =>
    rw [run, MW.failure]
    split
    · rename_i h
      have hb : y < l ∨ u < y := by
        by_contra! h'
        exact hs y h' h
      rw [ite_eq_left hb]
    · split <;> norm_num
  | succ N ih =>
    rw [run,hlaw,MW.failure,MW.avg,MW.avg]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _ _) (π.nonnegative j)

def drawPair (P : Proposal n M ((d+2)^M)) (e : Pairs M → Code M d) (β : ℝ) : Draw M :=
  fun f => ∑ p, (pairWeight P e β p / P.mass) * pairSample P e β p f

theorem drawPair_law (P : Proposal n M ((d+2)^M)) (e : Pairs M → Code M d)
    {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (hz : Decodes P e β) (h : 0 < P.mass)
    (f : (Fin M → ℝ) → ℝ) :
    drawPair P e β f = MW.avg (P.weights h) (fun j => f (P.data j)) := by
  rw [drawPair,(pooled_law P e hβ hz).2.2,div_eq_iff h.ne',mul_comm]
  exact (P.expectation h f).symm

end
end MinimaxTesting.Prefix
