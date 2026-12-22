import Statement.Theorem4.Target
import Statement.Theorem4.Pivots
import Statement.Theorem4.Table

/-! The common indexing used for the finite witnesses. -/
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Classical
namespace MinimaxTesting.Theorem4.Frame
open Matching Atoms
noncomputable section

abbrev Param := Set.Ioo (0:ℝ) 0.01
abbrev First := Bool ⊕ Fin 9
abbrev Second (D : ℕ) := (Bool × Fin D) ⊕ Fin (89998*D)
abbrev Site (D m : ℕ) :=
  Unit ⊕ ((Unit ⊕ First) ⊕ ((Unit ⊕ Second D) ⊕ (Unit ⊕ Fin m)))

variable {D m n : ℕ} {d : ℝ}

def bulk : Site D m := .inl ()
def primary (i : Bool) : Site D m := .inr (.inl (.inr (.inl i)))
def reserve (i : Bool × Fin D) : Site D m := .inr (.inr (.inl (.inr (.inl i))))

def signed (i : Bool) (t : Param) : ℝ := if i then t.val else -t.val

def rate (a b : ℝ) (i : Bool) (t : Param) : ℝ := a*b*Real.exp (signed i t)

structure Draw (D : ℕ) (d : ℝ) where
  L : Batch Param D d
  R : Batch Param D d
  t : Param
  u : Param

namespace Draw

def main (V : Draw D d) (i : Bool) : ℝ := if i then V.L.core V.t else V.R.core V.u
def aux (V : Draw D d) (i : Bool × Fin D) : ℝ :=
  if i.1 then V.L.wt V.t i.2 else V.R.wt V.u i.2
def arg (V : Draw D d) (i : Bool) : Param := if i then V.t else V.u
def loc (V : Draw D d) (i : Bool × Fin D) : Param := if i.1 then V.L.site i.2 else V.R.site i.2

def raw (V : Draw D d) (n : ℕ) (β : ℝ) : Site D m → ℝ :=
  Sum.elim (fun _ => β) (Sum.elim
    (Sum.elim (fun _ => 0) (Sum.elim (fun i => V.main i / (10*n)) (fun _ => 0)))
    (Sum.elim
      (Sum.elim (fun _ => 0) (Sum.elim (fun i => V.aux i / (10*n)) (fun _ => 0)))
      (fun _ => 0)))

end Draw

def weights (n : ℕ) (a w₁ w₂ w₃ : ℝ) (y₁ : First → ℝ)
    (y₂ : Second D → ℝ) (y₃ : Fin m → ℝ) : Site D m → ℝ :=
  Sum.elim (fun _ => a) (Sum.elim (Sum.elim (fun _ => w₁*(1-1/(n:ℝ))) y₁)
    (Sum.elim (Sum.elim (fun _ => w₂*(1-1/(n:ℝ))) y₂)
      (Sum.elim (fun _ => w₃*(1-1/(n:ℝ))) y₃)))

structure Pair (V : Draw D d) (m n : ℕ) (a b β : ℝ) where
  q : Site D m → ℝ
  rpos : ∀ i : Site D m, 0 ≤ V.raw n β i
  rsum : ∑ i : Site D m, V.raw n β i = 1
  qpos : ∀ i, 0 ≤ q i
  qsum : ∑ i, q i = 1
  base : q bulk = a
  pr : ∀ i, q (primary i) = V.main i / (10*n) * rate a b i (V.arg i)
  rs : ∀ i, q (reserve i) = V.aux i / (10*n) * rate a b i.1 (V.loc i)

namespace Pair
variable {V : Draw D d} {a b β : ℝ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
def law (W : Pair V m n a b β) (e : Site D m ↪ X) := table e (V.raw n β) W.rpos W.rsum
def alt (W : Pair V m n a b β) (e : Site D m ↪ X) := table e W.q W.qpos W.qsum
end Pair
end
end MinimaxTesting.Theorem4.Frame
