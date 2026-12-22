import Statement.Theorem4.Target
import Statement.Theorem4.Frame

/-! The exact responses of the finite witnesses factor through two batch averages. -/
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Classical

namespace MinimaxTesting.Theorem4.Bridge
open Matching Atoms _root_.MinimaxTesting.Theorem4.Frame
noncomputable section

universe u
variable {D m n : ℕ} {d a b β : ℝ} {V : Draw D d} {l r : ℝ≥0∞}

private def scaled (n : ℕ) (x y : ℝ≥0∞) :=
  ENNReal.ofReal ((10*(n:ℝ))⁻¹) * x + ENNReal.ofReal ((10*(n:ℝ))⁻¹) * y

/-- The preliminary averages l and r fix the total Q mass on the sites
outside the bulk and the two batches. -/
def model (n : ℕ) (a b β : ℝ) (l r : ℝ≥0∞) : Model Param where
  left g t := term g 1 (rate a b true t)
  right g t := term g 1 (rate a b false t)
  join g x y := term g β a + scaled n x y +
    (1 - (ENNReal.ofReal a + scaled n l r)) * g (0,1)

private def groups (f : Site D m → ℝ≥0∞) :=
  (f (primary true) + ∑ j, f (reserve (true, j))) +
  (f (primary false) + ∑ j, f (reserve (false, j)))

private def outside (f : Site D m → ℝ≥0∞) :=
  (f (.inr (.inl (.inl ()))) +
    ∑ j, f (.inr (.inl (.inr (.inr j))))) +
  (f (.inr (.inr (.inl (.inl ())))) +
    ∑ j, f (.inr (.inr (.inl (.inr (.inr j)))))) +
  ∑ j, f (.inr (.inr (.inr j)))

private theorem split_sites (f : Site D m → ℝ≥0∞) :
    ∑ i, f i = f bulk + groups f + outside f := by
  simp only [Site, First, Second, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type, Fintype.sum_bool, groups, primary, reserve, bulk, outside]
  ac_rfl

private theorem groups_eq (V : Draw D d) (n : ℕ) (f : Site D m → ℝ≥0∞)
    (h : Bool → Param → ℝ≥0∞)
    (hp : ∀ i, f (primary i) = ENNReal.ofReal (V.main i / (10*n)) * h i (V.arg i))
    (hs : ∀ i, f (reserve i) = ENNReal.ofReal (V.aux i / (10*n)) * h i.1 (V.loc i)) :
    groups f = scaled n (V.L.avg (h true) V.t) (V.R.avg (h false) V.u) := by
  have hn : 0 ≤ ((10*(n:ℝ))⁻¹) := by positivity
  simp only [groups, hp, hs, div_eq_inv_mul, ENNReal.ofReal_mul hn, scaled,
    Batch.avg, mul_add, Finset.mul_sum, mul_assoc]
  rfl

private theorem outside_mass (W : Pair V m n a b β)
    (hl : V.L.avg (fun t => ENNReal.ofReal (rate a b true t)) V.t = l)
    (hr : V.R.avg (fun t => ENNReal.ofReal (rate a b false t)) V.u = r) :
    outside (fun i => ENNReal.ofReal (W.q i)) = 1 - (ENNReal.ofReal a + scaled n l r) := by
  have hp (i : Bool) : 0 ≤ V.main i / (10*n) := W.rpos (primary i)
  have hs (i : Bool × Fin D) : 0 ≤ V.aux i / (10*n) := W.rpos (reserve i)
  have he := groups_eq V n (fun i => ENNReal.ofReal (W.q i))
    (fun i t => ENNReal.ofReal (rate a b i t))
    (fun i => by rw [W.pr i, ENNReal.ofReal_mul (hp i)])
    (fun i => by rw [W.rs i, ENNReal.ofReal_mul (hs i)])
  rw [hl, hr] at he
  have ht : (∑ i, ENNReal.ofReal (W.q i)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => W.qpos i), W.qsum, ENNReal.ofReal_one]
  rw [split_sites, W.base, he] at ht
  exact (ENNReal.sub_eq_of_eq_add_rev' ENNReal.one_ne_top ht.symm).symm

private theorem response (W : Pair V m n a b β)
    (hl : V.L.avg (fun t => ENNReal.ofReal (rate a b true t)) V.t = l)
    (hr : V.R.avg (fun t => ENNReal.ofReal (rate a b false t)) V.u = r)
    (g : Test) :
    (∑ i, term g (V.raw n β i) (W.q i)) =
      (model n a b β l r).join g
        (V.L.avg ((model n a b β l r).left g) V.t)
        (V.R.avg ((model n a b β l r).right g) V.u) := by
  let f := fun i : Site D m => term g (V.raw n β i) (W.q i)
  have he : groups f = scaled n
      (V.L.avg (fun t => term g 1 (rate a b true t)) V.t)
      (V.R.avg (fun t => term g 1 (rate a b false t)) V.u) := by
    apply groups_eq V n f (fun i t => term g 1 (rate a b i t))
    · intro i
      unfold f
      rw [W.pr i]
      exact term_ratio g (W.rpos (primary i))
    · intro i
      unfold f
      rw [W.rs i]
      exact term_ratio g (W.rpos (reserve i))
  have ho : outside f = outside (fun i => ENNReal.ofReal (W.q i)) * g (0,1) := by
    simp only [outside, f, Draw.raw, Sum.elim_inl, Sum.elim_inr, term_zero g (W.qpos _),
      add_mul, Finset.sum_mul]
  have hb : f bulk = term g β a := by unfold f; rw [W.base]; rfl
  rw [split_sites f, hb, he, ho, outside_mass W hl hr]
  rfl

/-- The exact Plan evaluator agrees with the abstract adaptive transcript. -/
theorem eval_eq {X : Type u} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (W : Pair V m n a b β) (e : Site D m ↪ X) (P : Plan)
    (hl : V.L.avg (fun t => ENNReal.ofReal (rate a b true t)) V.t = l)
    (hr : V.R.avg (fun t => ENNReal.ofReal (rate a b false t)) V.u = r) :
    P.eval (W.law e) (W.alt e) = run (model n a b β l r) V.L V.R V.t V.u P := by
  induction P with
  | output y => rw [Plan.eval, run]
  | ask g hg next ih =>
    have he : (∫⁻ x, g (densities (W.law e) (W.alt e) x)
        ∂((W.law e : Measure X) + (W.alt e : Measure X))) =
        (model n a b β l r).join g
          (V.L.avg ((model n a b β l r).left g) V.t)
          (V.R.avg ((model n a b β l r).right g) V.u) :=
      (query_table e _ W.rpos W.rsum _ W.qpos W.qsum g).trans (response W hl hr g)
    rw [Plan.eval, run]
    dsimp only
    rw [he, ih]

end
end MinimaxTesting.Theorem4.Bridge
