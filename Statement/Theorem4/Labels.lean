import Statement.Theorem4.Target

/-! Embed all forcing labels, the distinguished law, and any padding copies
into one experiment. The auxiliary supremum need not be attained. -/
set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting.Theorem4.Labels
universe u

/-- Place the forcing laws first, then fill all remaining indices with R. -/
theorem row {X : Type u} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    {n M : ℕ} {γ : ℝ} {A : Procedure} (hγ : 0 < γ) (hn : 0 < n) (hM : 2 ≤ M)
    (hA : Pointwise.{u} A) (R Q₀ : ProbabilityMeasure X) (F : ι → ProbabilityMeasure X)
    (hcard : 1 + Fintype.card ι ≤ M)
    (hR : 0.992 ≤ original n γ R Q₀)
    (hF : ∀ i, 0.992 ≤ original n γ (F i) Q₀)
    (hsmall : (A n γ).eval R Q₀ ≤ 0.989)
    (hforce : ∀ Q, (∀ i, 0.989 < original n γ (F i) Q) → Q = Q₀) :
    ∃ E : Experiment X n M, 0.992 ≤ optimise E (original n γ) ∧ report A γ E ≤ 0.989 := by
  classical
  let e := Fintype.equivFin ι
  let law (j : Fin M) :=
    if h : j.val < Fintype.card ι then F (e.symm ⟨j.val, h⟩) else R
  let E : Experiment X n M := ⟨hn, hM, law⟩
  let j₀ : Fin M := ⟨Fintype.card ι, by omega⟩
  let j (i : ι) : Fin M := ⟨(e i).val, by have := (e i).isLt; omega⟩
  have heR : E.R j₀ = R := by simp [E, law, j₀]
  have heF (i : ι) : E.R (j i) = F i := by simp [E, law, j]
  refine ⟨E, ?_, ?_⟩
  · unfold optimise
    refine le_trans ?_ (le_csSup ⟨1, ?_⟩ (Set.mem_range_self Q₀))
    · apply Finset.le_inf'
      intro c _
      change 0.992 ≤ original n γ (law c) Q₀
      unfold law
      split
      · exact hF _
      · exact hR
    · rintro _ ⟨Q, rfl⟩
      refine (Finset.inf'_le (fun c => original n γ (E.R c) Q) (Finset.mem_univ j₀)).trans ?_
      unfold original
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  · unfold report optimise
    refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨Q, rfl⟩
    by_contra! hgt
    have high (c : Fin M) : 0.989 < (A n γ).eval (E.R c) Q :=
      hgt.trans_le (Finset.inf'_le (fun i => (A n γ).eval (E.R i) Q) (Finset.mem_univ c))
    have heq : Q = Q₀ := hforce Q fun i => by
      rw [← heF]
      exact (high (j i)).trans_le (hA _ _ n γ hn hγ).2
    have h := high j₀
    rw [heR, heq] at h
    exact h.not_ge hsmall

end MinimaxTesting.Theorem4.Labels
