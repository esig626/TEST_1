import Statement
import Statement.TableMass

/-! Interface of the materialized proposal for the finite tape sampler. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution Counts
open Prefix (Pairs Proposal)

variable {M n d : ℕ}

structure EndSpec (g : Prepared d n) (D J M : ℕ) (p : Bin d → ℝ) : Prop where
  weight : ∀ x, (g.weight x : ℝ) = terminalDenom D J n d *
    terminal p (Power.ratio J) M n (state x)
  sum : (∑ x, g.weight x) = g.total
  total : (g.total : ℝ) = terminalDenom D J n d * Convolution.total p (Power.ratio J) M n
  le : g.total ≤ terminalDenom D J n d * M^n

structure PoolSpec (Q : Pool M d n) (P : Proposal n M ((d+2)^M))
    (e : Pairs M → Prefix.Code M d) (A : Pairs M → ℕ → ℕ) (s J : ℕ) : Prop where
  weight : ∀ p, (Q.weight p : ℝ) =
    ↑(2 * terminalDenom (denom s ((d+2)^M)) J n d : ℕ) * pairWeight P e (Power.ratio J) p
  sum : (∑ p, Q.weight p) = Q.mass
  mass : (Q.mass : ℝ) = ↑(2 * terminalDenom (denom s ((d+2)^M)) J n d : ℕ) * P.mass
  le : Q.mass ≤ 2^bitBound s J M n d
  diag : ∀ p, p.1 = p.2 → Q.get p = none
  pair : ∀ p : Pairs M, p.1 ≠ p.2 →
    let D := denom s ((d+2)^M)
    let c := Convolution.pair (e p) p.1 p.2
    ∃ g, Q.get p = some g ∧
      cached g.cache = Interval.caches (A p) (left M) (width M d) ∧
      Interval.Setup (A p) (left M) (width M d) D (bitBound s J M n d) (P.bin p) c
        (extended g.cache) n ∧
      EndSpec g D J M (grouped (P.bin p) c)

end MinimaxTesting.Table
