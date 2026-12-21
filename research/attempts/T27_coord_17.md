# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T27_coord_17 / T27 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 45c1adf33e0e7ae12d7501c4a7a7a77ea9b8738454db7bf281661afffd5aeeb9 |
| Exact question and method | Strengthen the successful output event to compare with the actual Fourier score of the supplied experiment and derive a tunable relative precision bound. |
| Dependencies and their verification status | OnlineTransfer and T16–26, preserving all prior statements and proofs. |

## Claims and history

**T27-D, sketch.** At `da0f660` the [deterministic comparison](../../Statement/DirectScore.lean) is made with $T$ for this very experiment. By [A16](A16_execution_01.md) an existential Approved witness alone would not express that conclusion. Put $A$ equal to total pair overlap, $A'$ the corrected proposal mass and $z$ the average optimizer output. On the interval supplied by T16, optimizing the uniform approximation gives $|A'z-T|\le22\eta A$. With $A/2\le A'\le 2A$ the value $y=\max(0,A'z-44\eta A')$ is at most T and
$$
T-y\le110\eta A\le110\eta M^2r\le220\eta M^2T.
$$
For $\eta=1/Q$ and any integer $Q\ge440M^3$ the stronger risk bound implies $T-y\le r/(4M)$. The proof uses $r\le 1-(1-T)^2$ and $T\ge0$.

**T27-P, sketch.** [DirectRisk](../../Statement/DirectRisk.lean) transfers both the original comparison and these bounds on the very same event. [DirectBudget](../../Statement/DirectBudget.lean) applies them to the adaptive finite bit law. For every positive K and every experiment with a supplied one-letter overlap at least $2^{-b}$, arbitrary pair code bijections, fixed accurate cumulative replies, dyadic off diagonal, there is a tree on HBR uniform bits reporting the capped terminal law. Failure including rejection has mass at most $2/K$. All other outcomes meet T27-D. The all-zero case of [C1](C1_cert_01.md) uses the score zero. An outcome cannot be recognized as accurate from its value alone.

## Tests and costs

On the good event [T26](T26_coord_16.md) and [T22](T22_allcells_01.md) give the finite comparison, liminf and limsup for both exponents and both limiting rate sets including boundaries on both grids under the simultaneous budget. The original mixture passes all but the general success exponent by [I3](I3_formal_02.md). The extra concrete bound permits targeting relative error $\zeta>0$ by also requiring $Q\ge220M^2/\zeta$.

Keep the analytical formula of [W4](../manuscripts/fourier.md). Replace $440M^3$ by Q throughout [T19](T19_coord_13.md) and [T20](T20_counts_01.md) with no extra optimizer dimensions or oracle types. At the indicated choice rounded up, $Q=O(e^{3n\gamma}+e^{2n\gamma}/\zeta)$ or $O(n^3+n^2/\zeta)$ respectively for fixed positive $\gamma$. Costs still depend on b and confidence. The full tree is not enumerated by an efficient method. [T33](T33_coord_20.md) is the separate pathwise integration attempt.
## Formal verification and outcome

| Exact type and proof | Revision | Formal command | Review |
| --- | --- | --- | --- |
| [`Cap.accurate_tree`](../../Statement/DirectBudget.lean) | `da0f660` | `bash scripts/verify.sh theorem Statement.DirectBudget MinimaxTesting.Cap.accurate_tree` | [A18](A18_order_01.md) |

Local Lean build passed with [pinned tools](../ENVIRONMENT.md). A joint target is planned to avoid duplicating the large export. Independent audit, transitive axiom checks and two-kernel replay remain pending. No impossibility conclusion.

## Classification replay on 2026-12-21

**Proved within the scope of `Cap.AccuracyClaims` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
