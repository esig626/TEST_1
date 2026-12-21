import Statement
import Statement.DirectScore

/-! Simultaneous control of the concrete score and the four-test comparisons. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.Prefix
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {M n C : ℕ} (E : Experiment X n M)

def precise (A η z : ℝ) : Prop :=
  good E A η z ∧ E.direct η (max 0 (A * z - 2 * (22 * η) * A))

theorem precise_risk (P : Proposal n M C) (h : 0 < P.mass)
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
    run draw next cost (fun y => ¬precise E P.mass η (y/N)) N (MW.start hM) 0 ≤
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
      ¬¬precise E P.mass η (y/N) := by
    apply not_not.mpr
    refine ⟨E.online_approved F hF h hη.1.le hs hl hu hx (y/N) ?_,
      E.direct_score F hF h hη.1.le hs hl hu hx (y/N) ?_⟩ <;>
      exact ⟨(le_div_iff₀ hn).mpr (by rw [mul_comm]; exact hy.1),
        (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact hy.2)⟩
  refine le_trans (run_bound draw _ _ hlaw _ _ _ _ _ hgood N (MW.start hM) 0) ?_
  exact MW.online hM hη (P.weights h) P.data P.data_nonneg (fun w i => G w (P.data i))
    (fun w i => hg w (P.data i)) (fun w i => hb w _ (P.data_nonneg i))
    (fun w i => he w _ (P.data_nonneg i)) N hN hsteps


open MinimaxTesting.Convolution
variable {d : ℕ}

theorem precise_sampler {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (e : Pairs M → Code M d) {δ : ℝ} (hd : 0 ≤ δ) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E β (e p)) δ (a p))
    {η : ℝ} (hη : η ∈ Set.Ioc (0:ℝ) 1) (hs : 440 * (M:ℝ)^3 * η ≤ 1)
    (hA : 0 < E.totalOverlap E.meanLaw) (hb : 1-η ≤ β^n)
    (hr : prefixRadius n M d δ ≤ η * E.totalOverlap E.meanLaw)
    (ht : (M:ℝ)^2 * (β^d * (M:ℝ)^n) ≤ η * E.totalOverlap E.meanLaw)
    (hM : 0 < M) (G : Weights M → (Fin M → ℝ) → Fin M → ℝ)
    (hg : ∀ w z i, 0 ≤ G w z i)
    (hu : ∀ w z, (∀ i, 0 ≤ z i) → ∀ i, G w z i ≤ M/η)
    (he : ∀ w z, (∀ i, 0 ≤ z i) → ∀ i,
      |G w z i - MW.pull η (Power.gain (MW.smooth hM hη w) z) i| ≤ η)
    (N : ℕ) (hN : 0 < N) (hsteps : Real.log M ≤ (η^2 / M) * η * N) :
    let P := approx E hβ e hd ha
    let next := fun w z => MW.step w (G w z) (hg w z) (η^2/M) (by have := hη.1; positivity)
    let cost := fun w z => MW.avg w (G w z)
    0 < P.mass ∧ (∑ p, pairWeight P e β p) = P.mass ∧
      run (drawPair P e β) next cost (fun y => ¬precise E P.mass η (y/N)) N (MW.start hM) 0 ≤
        2 / (N * η^2) := by
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm : (1:ℝ) ≤ (M:ℝ)^3 := one_le_pow₀ h1
  have he' : η ∈ Set.Icc (0:ℝ) (1/8) :=
    ⟨hη.1.le,by linarith [mul_le_mul_of_nonneg_right hm hη.1.le]⟩
  obtain ⟨hp,hl,hq,hv⟩ := proposal_error E hβ e hd ha hA he' hb hr ht
  let P := approx E hβ e hd ha
  have hz : Decodes P e β := fun _ _ _ => rfl
  exact ⟨hp,pooled_mass P e hβ hz, precise_risk E P hp _ (drawPair_law P e hβ hz hp)
    hη hs hl hq hv hM G hg hu he N hN hsteps⟩

end
end MinimaxTesting.Prefix
