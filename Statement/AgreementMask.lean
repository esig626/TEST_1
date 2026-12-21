import Statement
import Statement.AgreementTrace
import Statement.MaskExperiment

/-! Adaptive normalized likelihood queries on the translated mask experiment. -/

set_option autoImplicit false
open MeasureTheory
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

variable {F : Type*} [Fintype F] [Field F]
variable {M q n k t : ℕ} [NeZero M]

/-- The reference has the uniform hidden word law, with arbitrary public masks. -/
def uniformWords (F : Type*) [Fintype F] [Nonempty F] : Mask.Law (F → F) :=
  ⟨uniform (F → F), fun _ => (uniform_pos _).le, uniform_sum⟩

variable [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]

/-- One real scalar integral against the mean of the one-observation laws. -/
def maskOracle (D : Mask.Design (F → F) M q) (p : Mask.Law (F → F))
    (hn : 0 < n) (f : Mask.Query (F → F) M) : ℝ :=
  let E := Mask.row D p hn
  ∫ z, f z (fun i => E.letterDensity E.meanLaw i z)
    ∂(E.meanLaw : Measure (Mask.Obs (F → F) M))

/-- An exact common transcript output on actual mask rows, with every two-position
word marginal fixed and an explicit separation for the hidden two-word event.
The assertion does not convert the event to a gap in risks. -/
theorem mask_transcript {Y : Type*} (hcard : Fintype.card F = q) (ht : 2 ≤ t)
    (hq : 4 * t ^ 2 ≤ q)
    (hk : 2 * (k + q^4 + 1)^2 * (48 * t.factorial)^3 ≤ q^t)
    (hn : 0 < n) (D : Mask.Design (F → F) M q) (P : Probe (Mask.Query (F → F) M) Y k) :
    let U := uniformWords F
    ∃ (θ : F → Equiv.Perm F) (p : Mask.Law (F → F)),
      P.run (maskOracle D p hn) = P.run (maskOracle D U hn) ∧ SamePairs p.val U.val ∧
      (∑ x, |p.val x - codeLaw t θ x|) / 2 ≤ 1 / (16 * (t.factorial : ℝ)) ∧
      1 / (8 * (t.factorial : ℝ)) ≤ |noAgreement U.val - noAgreement p.val| := by
  intro U
  let c (f : Mask.Query (F → F) M) := (1 - D.rate) * f (.inl ()) (fun _ => 1)
  have he (p : Mask.Law (F → F)) : maskOracle D p hn = reply c (Mask.coeff D) p.val := by
    funext f
    exact Mask.row_query D p hn f
  obtain ⟨θ, p, hp, sp, hr, hm, htv, hgap⟩ :=
    adaptive_pairs hcard ht hq hk c (Mask.coeff D) P
  refine ⟨θ, ⟨p, hp, sp⟩, ?_, hm, htv, hgap⟩
  rw [he, he]
  exact hr

end
end MinimaxTesting.Agreement
