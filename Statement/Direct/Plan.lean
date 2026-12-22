import Statement
import Statement.Direct.Explicit
import Statement.Direct.Target

/-! A typed expression for T2. Only the input operation has access to an
observation. Size counts analytical operators, never quadrature nodes or
arithmetic instructions for computing a limit. -/

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal FourierTransform
namespace MinimaxTesting.Direct.Plan
noncomputable section

open Experiment
universe u
variable {X : Type u} [MeasurableSpace X] {M n : ℕ}

abbrev Signal (M : ℕ) := Fin M → ℝ → Power.LogVector M → ℂ

def observe (E : Experiment X n M) : Signal M := fun i d z =>
  ∫ x, Power.phase z (E.logVector E.meanLaw d x) ∂(E.R i : Measure X)

abbrev PairFn (M : ℕ) (α : Type) := Weights M → Weights M → α
abbrev Order := Set.Ioi (1 : ℝ)

/-- Closed operations. No arbitrary law-dependent body can be passed to a binder. -/
inductive Expr (m : ℕ) : Type → Type 1 where
  | observation : Expr m (Signal m)
  | payoff : Expr m (PairFn m (ℝ → ℝ → ℝ → Power.LogVector m → ℂ))
  | invert : Expr m (Signal m) →
      Expr m (PairFn m (ℝ → ℝ → ℝ → Power.LogVector m → ℂ)) →
      Expr m (PairFn m (ℝ → ℝ → ℝ → Fin m → ℝ → ℝ))
  | weight : Expr m (PairFn m (ℝ → ℝ → ℝ → Fin m → ℝ → ℝ)) →
      Expr m (PairFn m (ℝ → ℝ → ℝ → ℝ))
  | remove : Expr m (PairFn m (ℝ → ℝ → ℝ → ℝ)) → Expr m (PairFn m (ℝ → ℝ → ℝ))
  | energy : Expr m (PairFn m (ℝ → ℝ → ℝ)) → Expr m (PairFn m (ℝ → ℝ≥0∞))
  | log : Expr m (PairFn m (ℝ → ℝ≥0∞)) → Expr m (PairFn m (Order → EReal))
  | both : Expr m (PairFn m (Order → EReal)) →
      Expr m (ℝ → Fin m → Weights m → Order → EReal)
  | total : Expr m (ℝ → Fin m → Weights m → Order → EReal) → Expr m (ℝ → EReal)
  | bound : Expr m (ℝ → EReal) → Expr m ℝ

def Expr.eval (count : ℕ) (input : Signal M) : {α : Type} → Expr M α → α
  | _, .observation => input
  | _, .payoff => test
  | _, .invert a b => fun u v s t d i r =>
      (∫ z, (a.eval count input i d z)^count *
        𝓕 (b.eval count input u v s t r) z).re
  | _, .weight a => fun u v s t d =>
      ∑ i, u.val i * (⨆ r : ℝ, a.eval count input u v s t d i r)
  | _, .remove a => fun u v s t => limUnder atTop fun d : ℕ => a.eval count input u v s t d
  | _, .energy a => fun u v s => ⨆ k : ℕ, ENNReal.ofReal (a.eval count input u v s (perturb k))
  | _, .log a => fun u v p =>
      (↑((p.val - 1)⁻¹) : EReal) * ENNReal.log (a.eval count input u v (p.val - 1))
  | _, .both a => fun ε c w p =>
      max ((↑((1 - ε) ^ (p.val / (p.val - 1))) : EReal) *
        ↑(EReal.exp (-(a.eval count input (unitWeight c) w p))))
        (1 - (↑(ε ^ ((p.val - 1) / p.val)) : EReal) *
          ↑(EReal.exp ((↑((p.val - 1) / p.val) : EReal) * a.eval count input w (unitWeight c) p)))
  | _, .total a => fun ε =>
      ⨆ w : Weights M, ∑ c : Fin M, ⨆ p : Order, a.eval count input ε c w p
  | _, .bound a => sInf {ε : ℝ | ε ∈ Set.Ioc (0 : ℝ) 1 ∧ a.eval count input ε ≤ 1}

/-- Cost of b with k syntactic copies of a, including repeated binders. -/
def copies (b : Size) (k : ℕ) (a : Size) : Size :=
  ⟨b.integrals + k * a.integrals, b.terms + k * a.terms, b.dimension + k * a.dimension,
    b.parameters + k * a.parameters, b.constraints + k * a.constraints⟩

/-- Coordinate operations include a budget for the mean at every density,
the two blends, Fourier phases, cutoff and unit weights. An integral over X
has one law-access slot, with no assumption about the dimension of X. -/
def Expr.size : {α : Type} → Expr M α → Size
  | _, .observation => ⟨1, 64*(M+1)^2, 1, 0, 0⟩
  | _, .payoff => ⟨0, 128*(M+1), 0, 0, 0⟩
  | _, .invert a b => copies (copies ⟨2, 32*(M+1), 2*M, 0, 0⟩ 1 a.size) 1 b.size
  | _, .weight a => copies ⟨0, 4*M, 0, M, 0⟩ M a.size
  | _, .remove a => copies ⟨0, 4, 0, 1, 1⟩ 1 a.size
  | _, .energy a => copies ⟨0, 8, 0, 1, 1⟩ 1 a.size
  | _, .log a => copies ⟨0, 8, 0, 0, 0⟩ 1 a.size
  | _, .both a => copies ⟨0, 64*(M+1), 0, 0, 0⟩ 2 a.size
  | _, .total a => copies ⟨0, 8*(M+1), 0, 2*M, 2*M+1⟩ M a.size
  | _, .bound a => copies ⟨0, 8, 0, 1, 3⟩ 1 a.size

def program (m : ℕ) : Expr m ℝ :=
  .bound (.total (.both (.log (.energy (.remove (.weight (.invert .observation .payoff)))))))

theorem output (E : Experiment X n M) :
    (program M).eval n (observe E) = E.mixtureConverse := by
  change explicitValue E = _
  exact explicit_eq E

theorem counts (m : ℕ) :
    (program m).size.integrals = 6*m^2 ∧
    (program m).size.dimension = 2*m^2*(2*m+1) ∧
    (program m).size.total ≤ 1024*(m+1)^4 := by
  simp only [program, Expr.size, copies, Size.total]
  refine ⟨by ring, by ring, ?_⟩
  ring_nf
  gcongr <;> omega

theorem analytical :
    ∃ p : (m : ℕ) → Expr m ℝ, (∀ m, (p m).size.total ≤ 1024 * (m+1)^4) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {k m : ℕ} (E : Experiment Ω k m),
        (p m).eval k (observe E) = E.mixtureConverse :=
  ⟨program, fun m => (counts m).2.2, fun E => output E⟩

end
end MinimaxTesting.Direct.Plan
