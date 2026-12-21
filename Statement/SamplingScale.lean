import Statement
import Statement.PairSampler

/-! Bounds on the information scale, step count and terminal failure probability. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.Prefix
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {M n : ℕ}
variable (E : Experiment X n M)

theorem scale_lower (i j : Fin M) (hij : i ≠ j) {b : ℕ}
    (h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j) :
    (1/2:ℝ)^(b*n) ≤ E.totalOverlap E.meanLaw := by
  let μ := E.meanLaw
  let row (i : Fin M) := ∑ j ∈ Finset.univ.erase i, E.sampleOverlap μ i j
  have hrow (k l : Fin M) (hkl : k ≠ l) : E.sampleOverlap μ k l ≤ row k :=
    Finset.single_le_sum (f := E.sampleOverlap μ k) (fun r _ => E.sampleOverlap_nonneg μ k r)
      (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ _⟩)
  have hr : row j ≤ ∑ k ∈ Finset.univ.erase i, row k :=
    Finset.single_le_sum (f := row)
      (fun k _ => Finset.sum_nonneg (fun l _ => E.sampleOverlap_nonneg μ k l))
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
  have he : E.sampleOverlap μ i j = E.sampleOverlap μ j i := by
    unfold Experiment.sampleOverlap
    exact integral_congr_ae (.of_forall fun _ => min_comm _ _)
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h _).trans
    ((E.letterOverlap_pow_le_sample μ i j).trans ?_)
  change E.sampleOverlap μ i j ≤ (∑ k, row k)/2
  rw [← Finset.sum_erase_add _ row (Finset.mem_univ i)]
  linarith [hrow i j hij, hrow j i hij.symm]

theorem no_pair (h : ∀ i j, i ≠ j → E.letterOverlap E.meanLaw i j = 0) :
    E.minimaxRisk = 0 ∧ good E 0 0 0 := by
  have hr := (E.risk_zero_iff_letterOverlap_zero E.meanLaw E.meanLaw_spec.1).mpr h
  have ht := E.totalOverlap_bounds E.meanLaw E.meanLaw_spec.1
  rw [hr,mul_zero] at ht
  exact zero_mass E (le_antisymm ht.2 ht.1)

def steps (M Q K : ℕ) := M^2*Q^3 + 2*K*Q^2

theorem steps_bound {Q K : ℕ} (hm : 0 < M) (hq : 0 < Q) (hk : 0 < K) :
    let N := steps M Q K
    let η := 1 / (Q:ℝ)
    0 < N ∧ Real.log M ≤ (η^2/M)*η*N ∧ 2 / (N * η^2) ≤ (1:ℝ)/K := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hq' : (0:ℝ) < Q := by exact_mod_cast hq
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have hn : 0 < steps M Q K := by unfold steps; positivity
  have hn' : (0:ℝ) < steps M Q K := by exact_mod_cast hn
  have hl : (M:ℝ)^2*Q^3 ≤ steps M Q K := by exact_mod_cast Nat.le_add_right _ _
  have hu : 2*(K:ℝ)*Q^2 ≤ steps M Q K := by exact_mod_cast Nat.le_add_left _ _
  refine ⟨hn,?_,?_⟩
  · refine (Real.log_le_self hm'.le).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
    exact le_of_eq (by field_simp)
  · rw [div_le_div_iff₀ (by positivity) hk',one_mul]
    field_simp
    linarith

end
end MinimaxTesting.Prefix
