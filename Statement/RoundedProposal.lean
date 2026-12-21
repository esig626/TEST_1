import Statement
import Statement.PairEstimate
import Statement.Pushforward

/-! Comparison to a common rounded law even when each queried pair uses a
different ordering, with independent errors on cumulative answers. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting.Prefix
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M d : ℕ}
variable (E : Experiment X n M) {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1)
  (e : Pairs M → Code M d) {δ : ℝ} (hd : 0 ≤ δ) {a : Pairs M → ℕ → ℝ}
  (ha : ∀ p, close (bins E β (e p)) δ (a p))

def approx : Proposal n M ((d+2)^M) where
  bin p := law (bins E β (e p)) hd (ha p)
  z p x i := ∏ j, decode β (e p) (x j) i
  bounds p x i := vector_bounds hβ (e p) x i

def roundedMean (E : Experiment X n M) (β : ℝ) (d : ℕ)
    (f : (Fin M → ℝ) → ℝ) :=
  ∫ x, f (E.rounded β d x) ∂Measure.pi (fun _ : Fin n => (E.meanLaw : Measure X))

theorem as_path (β : ℝ) (d : ℕ) (g : (Fin M → ℝ) → ℝ) :
    roundedMean E β d g = pathMean (bins E β (radix M d)) n
      (fun x => g (fun i => ∏ j, decode β (radix M d) (x j) i)) :=
  (pathMean_rounded E β (radix M d) g).symm

theorem sum_path {C : ℕ} (b : Weights C) (z : (Fin n → Fin C) → Fin M → ℝ)
    (f : (Fin M → ℝ) → ℝ) :
    pathMean b n (fun x => Power.pairMass (z x) * f (z x)) =
      ∑ p : Pairs M, pathMean b n (fun x => tilt p (z x) * f (z x)) := by
  unfold pathMean
  simp_rw [← tilt_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sum_tilts (β : ℝ) (d : ℕ) (f : (Fin M → ℝ) → ℝ) :
    roundedMean E β d (fun v => Power.pairMass v * f v) =
      ∑ p : Pairs M, roundedMean E β d (fun v => tilt p v * f v) := by
  simp_rw [as_path E β d]
  exact sum_path _ (fun x i => ∏ j, decode β (radix M d) (x j) i) f

def prefixRadius (n M d : ℕ) (δ : ℝ) :=
  (M:ℝ)^2 * (n * (6 * ((d+2)^M : ℕ) * δ * (M:ℝ)^n))

include ha in
theorem per_pair_control (f : (Fin M → ℝ) → ℝ)
    (hf : ∀ v, (∀ i, v i ∈ Set.Icc (0 : ℝ) ((M:ℝ)^n)) → f v ∈ Set.Icc (0 : ℝ) 1) :
    |(approx E hβ e hd ha).evaluate f - roundedMean E β d (fun v => Power.pairMass v * f v)|
      ≤ prefixRadius n M d δ := by
  refine (approx E hβ e hd ha).evaluate_error (roundedMean E β d)
    (n * (6 * ((d+2)^M : ℕ) * δ * (M:ℝ)^n)) (sum_tilts E β d) ?_ f hf
  intro p g hg
  exact prefix_rounded_error E hβ (e p) hd (ha p) (B := (M:ℝ)^n) (by positivity) g hg

include ha in
theorem pair_control (v : Weights M) :
    let P := approx E hβ e hd ha
    let Y := roundedMean E β d Power.pairMass
    let Z := roundedMean E β d (Power.deficit v)
    |P.mass - Y| ≤ prefixRadius n M d δ ∧
      |P.value v - Z| ≤ prefixRadius n M d δ := by
  constructor
  · simpa only [Proposal.mass,mul_one] using
      per_pair_control E hβ e hd ha (fun _ => 1) (by intros; simp)
  · have he : roundedMean E β d (fun x => Power.pairMass x * Power.normalized v x) =
        roundedMean E β d (Power.deficit v) := by
      rw [as_path, as_path]
      refine congrArg (pathMean _ n) (funext fun x => ?_)
      exact (Power.normalize v (fun i => (vector_bounds hβ (radix M d) x i).1) E.labelsNonempty).2
    have h := per_pair_control E hβ e hd ha (Power.normalized v)
      (fun _ hx => (Power.normalize v (fun i => (hx i).1) E.labelsNonempty).1)
    rw [he] at h
    exact h

end
end MinimaxTesting.Prefix
