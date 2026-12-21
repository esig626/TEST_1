import Statement
import Statement.TablePool
import Statement.TableCost
import Statement.TableBounds

/-! Joint replay target for the shared integer convolution, terminal factors,
pooling and compatibility with the adaptive backward sampler. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution Counts
open Prefix (Pairs Proposal)
universe u

variable {M J n d s : ℕ}

/-- The complete tables, their compatibility with the sampler, and bounds
on every subtotal of either scan. -/
def Ready (Q : Pool M d n) (P : Proposal n M ((d+2)^M))
    (e : Pairs M → Prefix.Code M d) (A : Pairs M → ℕ → ℕ) (s J : ℕ) : Prop :=
  let B := bitBound s J M n d
  PoolSpec Q P e A s J ∧
  (∀ i (hi : i ≤ M*M),
    (sumUp (fun j => ((Q.pairs.get j).map Prepared.total).getD 0) i hi).out ≤ 2^B) ∧
  ∀ p g, Q.get p = some g → ∀ i (hi : i ≤ slots (n*d)),
    (sumUp g.terminal.get i hi).out ≤ 2^B

theorem PoolSpec.ready {Q : Pool M d n} {P : Proposal n M ((d+2)^M)}
    {e : Pairs M → Prefix.Code M d} {A : Pairs M → ℕ → ℕ}
    (h : PoolSpec Q P e A s J) (hm : 0 < M) (hn : 0 < n) : Ready Q P e A s J := by
  refine ⟨h,h.prefix,?_⟩
  intro p g hg i hi
  have hp : p.1 ≠ p.2 := by
    intro he
    rw [h.diag p he] at hg
    contradiction
  obtain ⟨g',hg',_,_,hterm⟩ := h.pair p hp
  obtain rfl := Option.some.inj (hg'.symm.trans hg)
  exact (hterm.prefix i hi).trans (stage_bounds hm hn d s J).2

/-- Use the supplied integer numerator function as the computational input. -/
theorem raw_spec (P : Proposal n M ((d+2)^M)) (e : Pairs M → Prefix.Code M d)
    (A : Pairs M → ℕ → ℕ) (hm : 0 < M) (hn : 0 < n) (hj : 0 < J)
    (hz : Decodes P e (Power.ratio J))
    (h : Data P e (fun p j => (A p j : ℝ) / 2^s) s) :
    Ready (assemble M d n J A).out P e A s J := by
  have ht := (poolSpec P e hm hn hj hz h).ready hm hn
  have he : (fun p => Interval.digits s (fun j => (A p j : ℝ) / 2^s)) = A := by
    funext p j
    exact Interval.digits_eq rfl
  rw [he] at ht
  exact ht

def Assembly : Prop :=
  Table.Guarantees ∧
  (∀ M d n J A, Extra M d n J A) ∧
  (∀ {M : ℕ}, 0 < M → ∀ J n b, ScaleBounds M J n b) ∧
  (∀ {M n : ℕ}, 0 < M → 0 < n → ∀ d s J,
    let T := terminalDenom (denom s ((d+2)^M)) J n d * M^n
    M^n*(J+1)^(n*d) ≤ T ∧ T ≤ 2^bitBound s J M n d) ∧
  (∀ {M d n s J : ℕ} (P : Proposal n M ((d+2)^M)) (e : Pairs M → Prefix.Code M d)
    (A : Pairs M → ℕ → ℕ), 0 < M → 0 < n → 0 < J →
    Decodes P e (Power.ratio J) → Data P e (fun p j => (A p j : ℝ) / 2^s) s →
    Ready (assemble M d n J A).out P e A s J) ∧
  (∀ {M d n s J : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M) (hj : 0 < J)
      (e : Pairs M → Prefix.Code M d) {a : Pairs M → ℕ → ℝ}
      (ha : ∀ p, Prefix.close (Prefix.bins E (Power.ratio J) (e p)) ((1/2:ℝ)^s) (a p)),
    (∀ p : Pairs M, p.1 ≠ p.2 → Ordered (e p) p.1 p.2) →
    (∀ p : Pairs M, p.1 ≠ p.2 → Dyadic s ((d+2)^M) (a p)) →
    let A := fun p => Interval.digits s (a p)
    let P := Prefix.approx E (Power.grid_budget hj n 0).1 e (delta_nonneg s) ha
    Ready (assemble M d n J A).out P e A s J)

theorem assembly : Assembly.{u} := by
  refine ⟨Table.guarantees,extra,scale_bounds,stage_bounds,raw_spec,?_⟩
  intro M d n s J X inst E hj e a ha ho hd
  exact (approx_spec E hj e ha ho hd).ready
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two) E.n_pos

end MinimaxTesting.Table
