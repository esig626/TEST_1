import Statement
import Statement.ReliabilityBinaryValue
import Statement.FormalRules

/-! The minimax risk of two observations from the finite binary experiment. -/

set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting.Reliability
noncomputable section

variable {d : ℕ} (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)) (w : Weights d)

private abbrev Obs (d : ℕ) := Fin d × Fin 2

private def pick (x : Sample (Obs d) 2) : Fin 2 :=
  if r (x 0).1 ≤ r (x 1).1 then (x 0).2 else (x 1).2

private def decoder : DecisionRule (Sample (Obs d) 2) 2 where
  weight c x := if c = pick r x then 1 else 0
  measurable_weight _ := measurable_of_countable _
  nonnegative _ _ := by split <;> simp
  sum_one _ := by simp

private theorem pair_mass (c : Fin 2) (x : Sample (Obs d) 2) :
    ((binary r hr w).sampleLaw c).real {x} =
      w.val (x 0).1 * w.val (x 1).1 *
      (bitProb (r (x 0).1) c (x 0).2 * bitProb (r (x 1).1) c (x 1).2) := by
  rw [measureReal_def, Experiment.sampleLaw, Measure.pi_singleton, Fin.prod_univ_two,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, binary_mass, binary_mass]
  ring

private theorem prefer_first {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1/2) (b a c : Fin 2) :
    bitProb p c b * bitProb q c a ≤ bitProb p b b * bitProb q b a := by
  fin_cases b <;> fin_cases a <;> fin_cases c <;> simp [bitProb] <;> linarith

private theorem pick_max (x : Sample (Obs d) 2) (c : Fin 2) :
    ((binary r hr w).sampleLaw c).real {x} ≤
      ((binary r hr w).sampleLaw (pick r x)).real {x} := by
  rw [pair_mass, pair_mass]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (w.nonnegative _) (w.nonnegative _))
  unfold pick
  split
  · exact prefer_first ‹_› (hr _).2 _ _ _
  · rw [mul_comm, mul_comm (bitProb _ (x 1).2 (x 0).2)]
    exact prefer_first (le_of_not_ge ‹_›) (hr _).2 _ _ _

private theorem total_success_le (K : DecisionRule (Sample (Obs d) 2) 2) :
    (∑ c, (binary r hr w).alpha K c c) ≤
      ∑ c, (binary r hr w).alpha (decoder r) c c := by
  simp only [Experiment.alpha, integral_fintype Integrable.of_finite, smul_eq_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun c x =>
    ((binary r hr w).sampleLaw c).real {x} * (decoder r).weight c x)]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ c, ((binary r hr w).sampleLaw (pick r x)).real {x} * K.weight c x :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (pick_max r hr w x c)
        (K.nonnegative c x)
    _ = _ := by rw [← Finset.mul_sum, K.sum_one]; simp [decoder]

private theorem sum_pair (f : Sample (Obs d) 2 → ℝ) :
    (∑ x, f x) = ∑ i, ∑ j, ∑ b, ∑ a, f ![(i,b),(j,a)] := by
  rw [← (finTwoArrowEquiv (Obs d)).symm.sum_comp f]
  simp only [Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem conditional_success (p q : ℝ) (c : Fin 2) :
    (∑ b : Fin 2, ∑ a : Fin 2,
      bitProb p c b * bitProb q c a * (if c = (if p ≤ q then b else a) then 1 else 0)) =
        1 - min p q := by
  by_cases h : p ≤ q
  · fin_cases c <;> simp [h, Fin.sum_univ_two, bitProb] <;> ring
  · fin_cases c <;> simp [h, min_eq_right (le_of_not_ge h), Fin.sum_univ_two, bitProb] <;> ring

private theorem decoder_success (c : Fin 2) :
    (binary r hr w).alpha (decoder r) c c = 1 - cost r w := by
  rw [Experiment.alpha, integral_fintype Integrable.of_finite, sum_pair]
  calc
    _ = ∑ i, ∑ j, w.val i * w.val j * (1 - min (r i) (r j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← conditional_success (r i) (r j) c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_eq_mul, pair_mass, mul_assoc (w.val _ * w.val _)]
      rfl
    _ = _ := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, w.sum_one, cost]

/-- On two independent draws, choosing the bit of the smaller error probability
attains the minimax risk. This includes ties, noiseless levels and zero weights. -/
theorem binary_risk : (binary r hr w).minimaxRisk = cost r w := by
  let E := binary r hr w
  refine le_antisymm ((E.minimaxRisk_le_global (decoder r)).trans ?_) ?_
  · rw [E.globalError_eq, Finset.sup'_le_iff]
    intro c _
    simp [E, decoder_success]
  · apply le_csInf E.errors_nonempty
    rintro _ ⟨K,rfl⟩
    have h := total_success_le r hr w K
    simp only [Fin.sum_univ_two, decoder_success] at h
    change E.alpha K 0 0 + E.alpha K 1 1 ≤ _ at h
    linarith [E.error_le_global K 0, E.error_le_global K 1]

end
end MinimaxTesting.Reliability
