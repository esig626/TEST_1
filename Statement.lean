module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The Rényi mixture converse

Frozen statement. The proof belongs in a separate module importing Statement.
The target is MinimaxTesting.MixtureTheorem, a proposition with no proof supplied.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace MinimaxTesting

noncomputable section

universe u

/-- Only the label set is finite. The sample has the product measurable space. -/
abbrev Sample (X : Type u) (n : ℕ) := Fin n → X

/-- The laws may coincide or be mutually singular. There is no prescribed prior. -/
structure Experiment (X : Type u) [MeasurableSpace X] (n M : ℕ) where
  n_pos : 0 < n
  M_ge_two : 2 ≤ M
  R : Fin M → ProbabilityMeasure X

/-- One randomised decision rule for all hypotheses, normalised at every sample. -/
structure DecisionRule (Ω : Type u) [MeasurableSpace Ω] (M : ℕ) where
  weight : Fin M → Ω → ℝ
  measurable_weight : ∀ c, Measurable (weight c)
  nonnegative : ∀ c x, 0 ≤ weight c x
  sum_one : ∀ x, (∑ c : Fin M, weight c x) = 1

/-- The entire simplex, including weights equal to zero. -/
structure Weights (M : ℕ) where
  val : Fin M → ℝ
  nonnegative : ∀ c, 0 ≤ val c
  sum_one : (∑ c : Fin M, val c) = 1

namespace Experiment

variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

/-- The product law under a fixed true label. -/
def sampleLaw (E : Experiment X n M) (c : Fin M) : Measure (Sample X n) :=
  Measure.pi (fun _ : Fin n => (E.R c : Measure X))

/-- The finite maxima below have at least one index. -/
theorem labelsNonempty (E : Experiment X n M) : (Finset.univ : Finset (Fin M)).Nonempty := by
  have h := E.M_ge_two
  exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- Selection probability, with the selected index first and the true index second. -/
def alpha (E : Experiment X n M) (K : DecisionRule (Sample X n) M)
    (selected truth : Fin M) : ℝ :=
  ∫ x, K.weight selected x ∂(E.sampleLaw truth)

/-- The maximum over true labels of the total probability of all incorrect decisions. -/
def globalError (E : Experiment X n M) (K : DecisionRule (Sample X n) M) : ℝ :=
  Finset.univ.sup' E.labelsNonempty fun c =>
    ∑ c' ∈ (Finset.univ : Finset (Fin M)).erase c, E.alpha K c' c

/-- The infimum ranges over all admissible randomised decision rules. -/
def minimaxRisk (E : Experiment X n M) : ℝ :=
  sInf (Set.range E.globalError)

/-- Density of the product law relative to the product of the dominating measure. -/
def productDensity (E : Experiment X n M) (μ : ProbabilityMeasure X)
    (c : Fin M) (x : Sample X n) : ℝ :=
  ∏ i : Fin n, ((E.R c : Measure X).rnDeriv (μ : Measure X) (x i)).toReal

/-- The weighted maximum likelihood integral in the dual representation. -/
def weightedIntegral (E : Experiment X n M) (μ : ProbabilityMeasure X) (w : Weights M) : ℝ :=
  ∫ x, (Finset.univ.sup' E.labelsNonempty fun c => w.val c * E.productDensity μ c x)
    ∂(Measure.pi (fun _ : Fin n => (μ : Measure X)))

/-- A convex mixture of product laws. The same weight vector applies to the entire sample. -/
def mixture (E : Experiment X n M) (w : Weights M) : Measure (Sample X n) :=
  ∑ c : Fin M, ENNReal.ofReal (w.val c) • E.sampleLaw c

end Experiment

/-- Rényi divergence for orders strictly above one. Failure of absolute continuity
and an infinite integral both give positive infinity. -/
def renyi {Ω : Type u} [MeasurableSpace Ω] (order : Set.Ioi (1 : ℝ))
    (P Q : Measure Ω) : EReal :=
  if P ≪ Q then
    (↑((order.val - 1)⁻¹) : EReal) *
      ENNReal.log (∫⁻ x, (P.rnDeriv Q x) ^ order.val ∂Q)
  else ⊤

/-- Keep both directions in the extended reals. An infinite forward divergence
gives zero and an infinite reverse divergence gives negative infinity for ε > 0. -/
def contribution {Ω : Type u} [MeasurableSpace Ω] (ε : ℝ)
    (P Q : Measure Ω) (order : Set.Ioi (1 : ℝ)) : EReal :=
  let a := order.val
  max
    ((↑((1 - ε) ^ (a / (a - 1))) : EReal) * ↑(EReal.exp (-(renyi order P Q))))
    (1 - (↑(ε ^ ((a - 1) / a)) : EReal) *
      ↑(EReal.exp ((↑((a - 1) / a) : EReal) * renyi order Q P)))

/-- One common auxiliary mixture, with a separate choice of order and direction
inside each summand. The infimum can be zero even though ε is strictly positive. -/
def Experiment.mixtureConverse {X : Type u} [MeasurableSpace X] {n M : ℕ}
    (E : Experiment X n M) : ℝ :=
  sInf {ε : ℝ | ε ∈ Set.Ioc (0 : ℝ) 1 ∧
    (⨆ w : Weights M, ∑ c : Fin M,
      ⨆ order : Set.Ioi (1 : ℝ), contribution ε (E.sampleLaw c) (E.mixture w) order) ≤ 1}

/-- Frozen proof target. The minimum is attained for every dominating probability
measure. The converse and the two accuracy inequalities hold for every experiment. -/
def MixtureTheorem : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M),
    (∀ μ : ProbabilityMeasure X, (∀ c, (E.R c : Measure X) ≪ (μ : Measure X)) →
      ∃ w : Weights M, (∀ v : Weights M, E.weightedIntegral μ w ≤ E.weightedIntegral μ v) ∧
        E.minimaxRisk = 1 - E.weightedIntegral μ w) ∧
    E.minimaxRisk ≥ E.mixtureConverse ∧
    E.mixtureConverse ≥ 1 - Real.sqrt (1 - E.minimaxRisk) ∧
    1 - Real.sqrt (1 - E.minimaxRisk) ≥ E.minimaxRisk / 2

end

end MinimaxTesting

end
