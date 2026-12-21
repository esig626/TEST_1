import Statement
import Statement.ProposalError
import Statement.RepeatedSampling

/-! A failure event stated directly in terms of the target finite comparisons. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.Prefix
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {M n C : ℕ} (E : Experiment X n M)

def good (A η z : ℝ) : Prop :=
  let y := max 0 (A * z - 2 * (22 * η) * A)
  FourierTests.Approved.{u} n M E.minimaxRisk E.mixtureConverse y ∧
    Transfer.Accurate E.minimaxRisk y ∧ 1 - y ≤ 3 * (1 - E.minimaxRisk)

theorem online_risk (P : Proposal n M C) (h : 0 < P.mass)
    (draw : Draw M) (hlaw : ∀ f, draw f = MW.avg (P.weights h) (fun j => f (P.data j)))
    {η : ℝ} (hη : η ∈ Set.Ioc (0:ℝ) 1) (hs : 440 * (M:ℝ)^3 * η ≤ 1)
    (hl : E.totalOverlap E.meanLaw ≤ 2 * P.mass)
    (hu : P.mass ≤ 2 * E.totalOverlap E.meanLaw)
    (ha : ∀ v, |P.value v - (1 - E.powerIntegral E.meanLaw ((M:ℝ)+2) v)| ≤
      10 * η * E.totalOverlap E.meanLaw)
    (hM : 0 < M) (G : Weights M → (Fin M → ℝ) → Fin M → ℝ)
    (hg : ∀ w z i, 0 ≤ G w z i)
    (hb : ∀ w z, (∀ i, 0 ≤ z i) → ∀ i, G w z i ≤ M/η)
    (he : ∀ w z, (∀ i, 0 ≤ z i) → ∀ i,
      |G w z i - MW.pull η (Power.gain (MW.smooth hM hη w) z) i| ≤ η)
    (N : ℕ) (hN : 0 < N) (hsteps : Real.log M ≤ (η^2 / M) * η * N) :
    let next := fun w z => MW.step w (G w z) (hg w z) (η^2/M) (by have := hη.1; positivity)
    let cost := fun w z => MW.avg w (G w z)
    run draw next cost (fun y => ¬good E P.mass η (y/N)) N (MW.start hM) 0 ≤
      2 / (N * η^2) := by
  let F := MW.objective (P.weights h) P.data
  let p := sSup (Set.range F)
  have hF (w) : F w ≤ 1 := MW.avg_le _ fun i =>
    (Power.normalize w (P.data_nonneg i) E.labelsNonempty).1.2
  have hx (v) : |P.mass * F v - (1 - E.powerIntegral E.meanLaw ((M:ℝ)+2) v)| ≤
      10 * η * E.totalOverlap E.meanLaw := by
    rw [show P.mass * F v = P.value v from P.normalized_value h v]
    exact ha v
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hgood (y : ℝ) (hy : y ∈ Set.Icc (N*(p-6*η)) (N*(p+2*η))) :
      ¬¬good E P.mass η (y/N) := by
    apply not_not.mpr
    apply E.online_approved F hF h hη.1.le hs hl hu hx
    exact ⟨(le_div_iff₀ hn).mpr (by rw [mul_comm]; exact hy.1),
      (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact hy.2)⟩
  refine le_trans (run_bound draw _ _ hlaw _ _ _ _ _ hgood N (MW.start hM) 0) ?_
  exact MW.online hM hη (P.weights h) P.data P.data_nonneg (fun w i => G w (P.data i))
    (fun w i => hg w (P.data i)) (fun w i => hb w _ (P.data_nonneg i))
    (fun w i => he w _ (P.data_nonneg i)) N hN hsteps

end
end MinimaxTesting.Prefix
