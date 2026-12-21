import Statement
import Statement.OutputRun
import Statement.AllCellsCouplingTests

/-! Restore a failure outcome to the subprobability law of the accumulated cost. -/
set_option autoImplicit false
open scoped Classical
namespace MinimaxTesting.Cap
noncomputable section
universe u

def payoff (g : ℝ → ℝ) : Option ℝ → ℝ
  | none => 0
  | some z => g z

def Reports (L : (ℝ → ℝ) → ℝ) {N : ℕ} (π : Weights N) (out : Fin N → Option ℝ) :=
  ∀ g, MW.avg π (fun j => payoff g (out j)) = L g

theorem report {L : (ℝ → ℝ) → ℝ} (h : Discrete L) (hu : L (fun _ => 1) ≤ 1) :
    ∃ (N : ℕ) (π : Weights N) (out : Fin N → Option ℝ), Reports L π out := by
  obtain ⟨ι,fi,w,z,hw,hz⟩ := h
  let e := (Fintype.equivFin (Option ι)).symm
  let v : Option ι → ℝ := fun j => Option.elim j (1 - L (fun _ => 1)) w
  have hv (j : Option ι) : 0 ≤ v j := by
    cases j
    · exact sub_nonneg.mpr hu
    · exact hw _
  have he : ∑ i, v (e i) = 1 := by
    rw [e.sum_comp v,Fintype.sum_option]
    change 1 - L (fun _ => 1) + ∑ i, w i = 1
    simp only [hz,mul_one,sub_add_cancel]
  let π : Weights (Fintype.card (Option ι)) := ⟨fun i => v (e i),fun i => hv _,he⟩
  refine ⟨_,π,fun i => Option.map z (e i),?_⟩
  intro g
  let f (j : Option ι) := v j * payoff g (Option.map z j)
  change (∑ i, f (e i)) = L g
  rw [e.sum_comp f,Fintype.sum_option,hz]
  simp [f,v,payoff]

def valid (ok : ℝ → Prop) : Option ℝ → Prop
  | none => False
  | some z => ok z

def bad {N : ℕ} (ok : ℝ → Prop) (out : Fin N → Option ℝ) :=
  Finset.univ.filter (fun j => ¬valid ok (out j))

theorem report_bad {N : ℕ} {L : (ℝ → ℝ) → ℝ} {π : Weights N} {out : Fin N → Option ℝ}
    (hr : Reports L π out) (ok : ℝ → Prop) :
    (∑ j ∈ bad ok out, π.val j) = 1 - L (fun z => if ok z then 1 else 0) := by
  rw [← hr, ← π.sum_one, MW.avg, ← Finset.sum_sub_distrib,bad,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases he : out j with
  | none => simp [valid,payoff]
  | some z => by_cases h : ok z <;> simp [valid,payoff,h,π.sum_one]

theorem report_valid {N n M L : ℕ} {r b : ℝ} {F : (ℝ → ℝ) → ℝ}
    {π : Weights N} {out : Fin N → Option ℝ} (hr : Reports F π out)
    (ok : ℝ → Prop) (score : ℝ → ℝ)
    (hv : ∀ z, ok z → FourierTests.Approved.{u} n M r b (score z))
    (he : 1 - F (fun z => if ok z then 1 else 0) ≤ 2 / (AllCells.budget L n M:ℝ)) :
    AllCells.ValidLaw.{u} L n M r b π (bad ok out)
      (fun j => Option.elim (out j) 0 score) := by
  refine ⟨(report_bad hr ok).trans_le he,?_⟩
  intro j hj
  have ht : valid ok (out j) := by simpa [bad] using hj
  change FourierTests.Approved.{u} n M r b (Option.elim (out j) 0 score)
  cases hc : out j with
  | none => rw [hc] at ht; exact False.elim ht
  | some z => rw [hc] at ht; exact hv z ht

end
end MinimaxTesting.Cap
