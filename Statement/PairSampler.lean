import Statement
import Statement.SamplingRisk

/-! One-draw prefix accuracy suffices for a high-probability output. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.Prefix
open MinimaxTesting.Convolution
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {M n d : ℕ} (E : Experiment X n M)

theorem zero_mass (h : E.totalOverlap E.meanLaw = 0) :
    E.minimaxRisk = 0 ∧ good E 0 0 0 := by
  have hr := le_antisymm ((E.totalOverlap_bounds E.meanLaw E.meanLaw_spec.1).1.trans_eq h)
    E.minimaxRisk_mem.1
  have hc : FourierTests.Cell.{u} n M E.minimaxRisk E.mixtureConverse
      (E.fourierConverse E.meanLaw) :=
    ⟨X,inferInstance,E,E.meanLaw,E.meanLaw_spec.1,rfl,rfl,rfl⟩
  have ht := Transfer.interval (FourierTests.cell_tests hc).2.1
  have ha : FourierTests.Approved.{u} n M E.minimaxRisk E.mixtureConverse 0 := by
    refine ⟨_,hc,ht.1,?_⟩
    rw [hr,zero_div,sub_zero]
    exact ht.2.1.trans_eq hr
  refine ⟨hr,?_⟩
  simpa only [good,mul_zero,sub_zero,max_self] using And.intro ha (FourierTests.margin ha)

theorem sampler {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1)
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
      run (drawPair P e β) next cost (fun y => ¬good E P.mass η (y/N)) N (MW.start hM) 0 ≤
        2 / (N * η^2) := by
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm : (1:ℝ) ≤ (M:ℝ)^3 := one_le_pow₀ h1
  have he' : η ∈ Set.Icc (0:ℝ) (1/8) :=
    ⟨hη.1.le,by linarith [mul_le_mul_of_nonneg_right hm hη.1.le]⟩
  obtain ⟨hp,hl,hq,hv⟩ := proposal_error E hβ e hd ha hA he' hb hr ht
  let P := approx E hβ e hd ha
  have hz : Decodes P e β := fun _ _ _ => rfl
  exact ⟨hp,pooled_mass P e hβ hz, online_risk E P hp _ (drawPair_law P e hβ hz hp)
    hη hs hl hq hv hM G hg hu he N hN hsteps⟩

end
end MinimaxTesting.Prefix
