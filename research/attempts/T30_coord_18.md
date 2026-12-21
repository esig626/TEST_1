# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T30_coord_18 / T30 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | da0f6600994e8d995c2a599f4f38d662945362bfaa97ebd2e03590add9fe16c1 |
| Exact question and method | Prove equality-sensitive necessary and sufficient tests for each sample size by varying the order of the one-letter Fourier kernel and proving uniform convergence with a finite order gap. |
| Dependencies and their verification status | Verified power comparison and Fourier inversion of W4. Interim A17 suggestion. |

## Claims and history

**T30, sketch.** At `b81fd23`, vary only the integer order $p=k+2$ inside [the elementary Fourier kernel](../../Statement/OrderFourier.lean) of the single-observation comparison. No private-label padding or change of experiment is required. For every dominating probability measure and every $k\ge0$, put $a_k=1-1/p$. The [proof](../../Statement/OrderTests.lean) gives
$$
a_kr\le T_k\le r,\qquad 1-T_k\le\min\{(1-r)^{a_k},M^{1/p}(1-r)\}.
$$
The first inequality follows from the second display bound by weighted arithmetic-geometric means. Thus the gap is at most $r/p$. Squeezing shows $T_k\to r$ and $\sup_k T_k=r$. For each n,M separately and all real tolerances,
$$
r\le\varepsilon\iff\forall k,\ T_k\le\varepsilon,\qquad
r\ge1-\varepsilon\iff\forall k,\ T_k\ge a_k(1-\varepsilon).
$$
Both directions include equality. This addresses [A17](A17_scope_01.md). A threshold comparison at the single order $M+2$ by itself had separated necessary and sufficient tests. The countable refinement does not imply a finite exact decision procedure.

## Tests and cost

Use the scalar optimization $\sup_k$ or the displayed all-order tests. The supremum equals the frozen risk, hence preserves finite accuracy, both lower and upper exponent limits including exact zeros, both limiting rate sets with their boundaries and all intermediate behavior on both paths. For the benchmark itself see [F1](F1_formal_01.md) and [I3](I3_formal_02.md). In particular $B\le\sup_k T_k\le1-(1-B)^2$ follows by the verified finite mixture guarantee.

There is one extra unbounded integer parameter compared with [W4](../manuscripts/fourier.md), no additional integral dimension and no change in the number of M-term sums per integrand. There are M weights, two continuous scalar parameters and one integer, with a single parametrized one-letter transform. The number of terms is linear in M, thus exponential or linear in n on the respective paths. A literal enumeration uses countably many orders, with no finite worst case certified at equality on either grid. The gap bound allows a single order at least the reciprocal absolute tolerance for analytic truncation. Numerical Fourier integration still requires its own error control. T27 evaluates the particular order $M+2$ at stated precision under different access, without having to enumerate orders.
## Formal verification and outcome

| Exact type and proof | Revision | Formal command | Review |
| --- | --- | --- | --- |
| [`Experiment.order_tests`](../../Statement/OrderTests.lean) | `b81fd23` | `bash scripts/verify.sh theorem Statement.OrderTests MinimaxTesting.Experiment.order_tests` | [A18](A18_order_01.md) |

Local Lean build passed with [pinned tools](../ENVIRONMENT.md). A joint target is planned to avoid duplicating the large export. Independent audit, transitive axiom checks and two-kernel replay remain pending. No impossibility conclusion.

## Classification replay on 2026-12-21

**Proved within the scope of `Experiment.OrderClaims` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
