module

public import Statement

/-!
# Exact Rényi tensorisation for a product against a mixture of products

The frozen question is `MinimaxTesting.Exact.Target`. It is a proposition,
not a proof. The right side is a uniform series of finite groups. Its only
sample size input is the exponent in `Group.eval`. No formula for the
unknown groups at general orders is prescribed here.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology

namespace MinimaxTesting.Exact

noncomputable section

universe u

abbrev Order := Set.Ioi (1 : ℝ)

/-- A finite linear combination of powers of one observation integrals.
Each integrand can see only the vector of densities at a single point. -/
structure Group (M : ℕ) where
  width : ℕ
  coeff : Fin width → ℝ
  kernel : Fin width → (Fin M → ℝ) → ℝ

/-- The same recipe must serve every space, sample size and family of laws.
Its inputs are M, the order, the distinguished label, the weights and k. -/
abbrev Recipe := (M : ℕ) → Order → Fin M → Weights M → ℕ → Group M

variable {X : Type u} [MeasurableSpace X] {M n : ℕ}

/-- Arbitrary finite nonnegative versions of all densities against μ. -/
def Densities (E : Experiment X n M) (μ : Measure X) (r : Fin M → X → ℝ) : Prop :=
  ∀ j, Measurable (r j) ∧ (∀ x, 0 ≤ r j x) ∧
    μ.withDensity (fun x => ENNReal.ofReal (r j x)) = (E.R j : Measure X)

/-- Lean's real integral defaults to zero for a nonintegrable function.
Require genuine integrability for every entry, including zero coefficients. -/
def Group.admissible (g : Group M) (μ : Measure X) (r : Fin M → X → ℝ) : Prop :=
  ∀ i, Integrable (fun x => g.kernel i (fun j => r j x)) μ

def Group.eval (g : Group M) (μ : Measure X) (r : Fin M → X → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin g.width,
    g.coeff i * (∫ x, g.kernel i (fun j => r j x) ∂μ) ^ n

/-- The supplied order two benchmark, one complete bracket at index k.
The sum for ℓ = 0 has one empty tuple. The quotient is zero where h = 0. -/
def orderTwoGroup (μ : Measure X) (r : Fin M → X → ℝ)
    (c : Fin M) (w : Weights M) (k n : ℕ) : ℝ :=
  let h := fun x => sSup (Set.range (fun j : Fin M => r j x))
  ∑ l ∈ Finset.range (k + 1),
    ((-1 : ℝ) ^ l * (Nat.choose k l : ℝ)) *
      ∑ J : Fin l → Fin M, (∏ i : Fin l, w.val (J i)) *
        (∫ x, (if h x = 0 then 0 else
          (r c x ^ 2 * ∏ i : Fin l, r (J i) x) / (h x) ^ (l + 1)) ∂μ) ^ n

/-- Convergence is for the ordered partial sums of *whole* groups.
The limit is in the extended reals, including positive infinity.
The divergence on the left is the repository's independent RN definition. -/
def Realises (S : Recipe) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M)
    (μ : Measure X) [SigmaFinite μ] (r : Fin M → X → ℝ), Densities E μ r →
    ∀ (a : Order) (c : Fin M) (w : Weights M),
      (∀ k, (S M a c w k).admissible μ r) ∧
      (a.val = 2 → ∀ k, (S M a c w k).eval μ r n = orderTwoGroup μ r c w k n) ∧
      ∃ z : ℝ≥0∞, 1 ≤ z ∧
        Tendsto (fun N : ℕ =>
          (↑(∑ k ∈ Finset.range N, (S M a c w k).eval μ r n) : EReal))
          atTop (𝓝 (z : EReal)) ∧
        renyi a (E.sampleLaw c) (E.mixture w) =
          (↑((a.val - 1)⁻¹) : EReal) * ENNReal.log z

/-- The witness is chosen before the experiment and n. -/
def Target : Prop := ∃ S : Recipe, Realises.{u} S

/-- A negative resolution must exclude the entire frozen class. -/
def Impossible : Prop := ¬ Target.{u}

end

end MinimaxTesting.Exact

end
