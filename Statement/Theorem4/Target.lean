import Statement

/-!
Theorem 4, converse only. This file poses a question. It supplies no proof.
The reference may see the product experiment. The candidate may ask only
one observation questions. See research/theorem4/BRIEF.md for the additional
requirements on implementing the queries and the scalar computation.
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal Classical

namespace MinimaxTesting.Theorem4
noncomputable section
universe u

/-- The algorithm chooses its questions without receiving an experiment, a
sample, a measure or a density function. At a query point it sees just the
two densities at the same observation. Replies can determine later queries. -/
inductive Plan where
  | output (value : ℝ)
  | ask (g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) (hg : Measurable g)
      (next : ℝ≥0∞ → Plan)

/-- Every possible response path is charged, including an infinite reply.
This measures query depth only. It does not certify arithmetic or bit cost. -/
def Plan.within : Plan → ℕ → Prop
  | .output _, _ => True
  | .ask _ _ _, 0 => False
  | .ask _ _ next, k + 1 => ∀ a, (next a).within k

variable {X : Type u} [MeasurableSpace X]

/-- R + Q dominates the pair even in the presence of singular parts.
The common scaling of the densities cancels in the likelihood ratio. -/
def densities (R Q : ProbabilityMeasure X) (x : X) : ℝ≥0∞ × ℝ≥0∞ :=
  let μ := (R : Measure X) + (Q : Measure X)
  ((R : Measure X).rnDeriv μ x, (Q : Measure X).rnDeriv μ x)

/-- The sole law access is this integral on X. -/
def Plan.eval (R Q : ProbabilityMeasure X) : Plan → ℝ
  | .output y => y
  | .ask g _ next =>
      let a := ∫⁻ x, g (densities R Q x) ∂((R : Measure X) + (Q : Measure X))
      (next a).eval R Q

/-- Exact left tail in Theorem 4(i), including equality. Under R all
numerators are positive almost surely. A zero denominator there means
positive infinity and excludes the sample. The first clause implements
the zero numerator convention on the remaining R-null samples. -/
def original (n : ℕ) (γ : ℝ) (R Q : ProbabilityMeasure X) : ℝ :=
  let d := densities R Q
  let S := Measure.pi (fun _ : Fin n => (R : Measure X))
  (S {x : Sample X n |
    (∃ i, (d (x i)).1 = 0) ∨
    ((∀ i, (d (x i)).2 ≠ 0) ∧
      (∑ i : Fin n, Real.log ((d (x i)).1.toReal / (d (x i)).2.toReal)) ≤
        (n : ℝ) * γ - Real.log (n : ℝ))}).toReal

/-- Exactly one Q serves the entire finite minimum. -/
def optimise {n M : ℕ} (E : Experiment X n M)
    (f : ProbabilityMeasure X → ProbabilityMeasure X → ℝ) : ℝ :=
  sSup (Set.range (fun Q : ProbabilityMeasure X =>
    Finset.univ.inf' E.labelsNonempty (fun c => f (E.R c) Q)))

def count (n : ℕ) (γ : ℝ) : ℕ := ⌈Real.exp ((n : ℝ) * γ)⌉₊

/-- One fixed law per index, with a prescribed set of M distinct indices
for each M. The laws themselves need not be distinct. There is no nesting
condition. Values at inadmissible initial indices do not enter the limit. -/
def along {I : Type u} (R : I → ProbabilityMeasure X) (C : (M : ℕ) → Fin M ↪ I)
    (γ : ℝ) (f : ∀ {n M : ℕ}, Experiment X n M → ℝ) (n : ℕ) : ℝ :=
  if hn : 0 < n then
    if hM : 2 ≤ count n γ then
      f (n := n) (M := count n γ) ⟨hn, hM, fun c => R (C (count n γ) c)⟩
    else 0
  else 0

/-- One uniform prescription. Only n, γ and the replies to the single
observation queries are available to the evaluator. -/
abbrev Procedure := ℕ → ℝ → Plan

def report (A : Procedure) (γ : ℝ) {n M : ℕ} (E : Experiment X n M) : ℝ :=
  optimise E (fun R Q => (A n γ).eval R Q)

/-- The tensorised expression must actually be a lower bound on the
specified probability, for each pair, including all boundary cases. -/
def Pointwise (A : Procedure) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (R Q : ProbabilityMeasure X)
    (n : ℕ) (γ : ℝ), 0 < n → 0 < γ →
      (A n γ).eval R Q ∈ Set.Icc 0 (original n γ R Q)

/-- The bound must pass through the common supremum and finite minimum to
the original minimax error, with the finite remainder of Theorem 4(i). -/
def FiniteConverse (A : Procedure) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M)
    (γ : ℝ), 0 < γ → M = count n γ →
      report A γ E - 1 / (n : ℝ) ≤ E.minimaxRisk

/-- Retain every original sufficient level and prove the implication back
to the optimal global error. No limit of the error is assumed to exist. -/
def Preserves (A : Procedure) : Prop :=
  ∀ {X I : Type u} [MeasurableSpace X]
    (R : I → ProbabilityMeasure X) (C : (M : ℕ) → Fin M ↪ I)
    (γ ε : ℝ), 0 < γ → 0 < ε → ε < 1 →
    let before := along R C γ (fun {n _} E => optimise E (original n γ))
    let after := along R C γ (fun E => report A γ E)
    let risk := along R C γ (fun E => E.minimaxRisk)
    (ε ≤ liminf before atTop → ε ≤ liminf after atTop) ∧
    (ε ≤ liminf after atTop → ε ≤ liminf risk atTop)

/-- Polynomially many one observation queries per pair at each fixed rate.
A separate, verified evaluation cost argument is required for a final verdict. -/
def QueryBudget (A : Procedure) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ b k : ℕ, ∀ n : ℕ, 0 < n →
    (A n γ).within (b * (n + 1) ^ k)

def Meets (A : Procedure) : Prop :=
  QueryBudget A ∧ Pointwise.{u} A ∧ FiniteConverse.{u} A ∧ Preserves.{u} A

/-- Frozen existence question. A disproof has type ¬ Target.{u}. -/
def Target : Prop := ∃ A : Procedure, Meets.{u} A

end
end MinimaxTesting.Theorem4
