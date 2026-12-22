import Statement

/-! Uniform target and literal negation. A model parameter is an explicit scope
boundary. A proof for one model requires an independent review of its semantics.
In particular, a negative result also requires coverage of every admissible procedure. -/
set_option autoImplicit false
namespace MinimaxTesting.Direct
noncomputable section
universe u v
abbrev Accuracy := Set.Ioo (0 : ℝ) 1

def Within (δ : Accuracy) (B y : ℝ) : Prop :=
  0 ≤ B - y ∧ B - y ≤ δ.val * min B (1 - B)

structure Size where
  integrals : ℕ
  terms : ℕ
  dimension : ℕ
  parameters : ℕ
  constraints : ℕ

def Size.total (s : Size) :=
  s.integrals + s.terms + s.dimension + s.parameters + s.constraints

/-- Scope schema. The semantics, size derivation, direct derivation and
evaluation accounting require concrete instantiation and review. -/
structure Model where
  Program : Type v
  run : Program → Accuracy → {X : Type u} → [MeasurableSpace X] →
    {n M : ℕ} → Experiment X n M → ℝ
  expanded : Program → Accuracy → ℕ → {X : Type u} → [MeasurableSpace X] →
    {n M : ℕ} → Experiment X n M → Size
  permitted : Program → Prop

def Small (A : Model.{u,v}) (p : A.Program) : Prop :=
  ∀ (δ : Accuracy) (precision : ℕ), ∃ C k : ℕ, ∀ {X : Type u} [MeasurableSpace X]
    {n M : ℕ} (E : Experiment X n M),
    (A.expanded p δ precision E).total ≤ C * (M + 1) ^ k

def Exact (A : Model.{u,v}) (p : A.Program) : Prop :=
  ∀ (δ : Accuracy) {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M),
    A.run p δ E = E.mixtureConverse

def Approximate (A : Model.{u,v}) (p : A.Program) : Prop :=
  ∀ (δ : Accuracy) {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M),
    Within δ E.mixtureConverse (A.run p δ E)

def Target (A : Model.{u,v}) : Prop :=
  ∃ p : A.Program, A.permitted p ∧ Small A p ∧ (Exact A p ∨ Approximate A p)

def Impossible (A : Model.{u,v}) : Prop := ¬ Target A

end
end MinimaxTesting.Direct
