import Statement
import Statement.RoundedProposal
import Statement.ProposalLaw

/-! Uniform comparison with the power objective from two explicit tolerances. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.Prefix
noncomputable section
universe u

theorem compare_error {A η b r D F Y Z y z : ℝ}
    (hA : 0 < A) (hη : η ∈ Set.Icc (0:ℝ) (1/8))
    (hb : b ∈ Set.Icc (1-η) 1) (hr : r ≤ η*A) (hd : D ≤ η*A)
    (hF : F ≤ A) (hY : Y ≤ A ∧ b*A ≤ Y + D) (hZ : Z ≤ F ∧ b*F ≤ Z + D)
    (hy : |y-Y| ≤ r) (hz : |z-Z| ≤ r) :
    0 < y ∧ A ≤ 2*y ∧ y ≤ 2*A ∧ |z-F| ≤ 10*η*A := by
  have hu := mul_le_mul_of_nonneg_right hη.2 hA.le
  have hl := mul_le_mul_of_nonneg_right hb.1 hA.le
  have ht := mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr hb.2)
  have he := mul_nonneg hη.1 hA.le
  rcases abs_le.mp hy with ⟨hy₁,hy₂⟩
  rcases abs_le.mp hz with ⟨hz₁,hz₂⟩
  refine ⟨?_,?_,?_,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

variable {X : Type u} [MeasurableSpace X] {n M d : ℕ}
variable (E : Experiment X n M) {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1)
  (e : Pairs M → Code M d) {δ : ℝ} (hd : 0 ≤ δ) {a : Pairs M → ℕ → ℝ}
  (ha : ∀ p, close (bins E β (e p)) δ (a p))

theorem proposal_error {η : ℝ} (hA : 0 < E.totalOverlap E.meanLaw)
    (hη : η ∈ Set.Icc (0:ℝ) (1/8)) (hb : 1-η ≤ β^n)
    (hr : prefixRadius n M d δ ≤ η * E.totalOverlap E.meanLaw)
    (ht : (M:ℝ)^2 * (β^d * (M:ℝ)^n) ≤ η * E.totalOverlap E.meanLaw) :
    let P := approx E hβ e hd ha
    let A := E.totalOverlap E.meanLaw
    0 < P.mass ∧ A ≤ 2 * P.mass ∧ P.mass ≤ 2 * A ∧
    ∀ w, |P.value w - (1 - E.powerIntegral E.meanLaw ((M:ℝ)+2) w)| ≤ 10*η*A := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast E.M_ge_two
  have hp : 1 ≤ (M:ℝ)+2 := by linarith
  have hl := E.totalOverlap_bounds E.meanLaw E.meanLaw_spec.1
  obtain ⟨v,hv,hv'⟩ := E.dual E.meanLaw E.meanLaw_spec.1
  have he (w : Weights M) : 1 - E.powerIntegral E.meanLaw ((M:ℝ)+2) w ≤
      E.totalOverlap E.meanLaw := by
    apply le_trans _ hl.1
    rw [hv']
    exact sub_le_sub_left ((hv w).trans
      (E.powerIntegral_bounds E.meanLaw E.meanLaw_spec.1 hp w).1) _
  have hb' : β^n ∈ Set.Icc (1-η) 1 := ⟨hb,pow_le_one₀ hβ.1 hβ.2⟩
  have hu : β^d * (M:ℝ)^n ≤ (M:ℝ)^2 * (β^d * (M:ℝ)^n) :=
    le_mul_of_one_le_left (mul_nonneg (pow_nonneg hβ.1 _) (by positivity)) (by nlinarith)
  have h (w : Weights M) := by
    have h1 := E.rounded_integrals hβ d w
    have h2 := pair_control E hβ e hd ha w
    exact compare_error hA hη hb' hr ht (he w) h1.1
      ⟨h1.2.1,h1.2.2.trans (add_le_add_right hu _)⟩ h2.1 h2.2
  exact ⟨(h v).1, (h v).2.1, (h v).2.2.1, fun w => (h w).2.2.2⟩

end
end MinimaxTesting.Prefix
