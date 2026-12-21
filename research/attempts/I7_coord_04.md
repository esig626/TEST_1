# Attempt record

Copy this file for each attempt and link the copy from the [board](../BOARD.md). Retain earlier entries when the status changes.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I7_coord_04 / I7 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 6b6314b9fb10f284b1a52b10f3d3608675d7b8820982e98d6d023c1f8ce6eb00 |
| Exact question and method | Combine I5 and I6 for arbitrary adaptive finite scalar query procedures with exact real answers, and establish a sufficient recovery input. |
| Dependencies and their verification status | I5, I6 under development. |

## Claims

| ID | Exact claim and assumptions | Label | Lean declaration |
| --- | --- | --- | --- |
| I7-T | Every depth-k deterministic tree of adaptive real queries has k locations, possibly padded, that force the same output on any matching oracle. | proved | [Plan.trace](../../Statement/ExactTrace.lean#L20) |
| I7-I | If $c>0$ and $2(k+2)<cd$, some d public levels and one fixed law w satisfy the following. For every depth-k tree there exists a law v giving the same output and $e(w)<c e(v)$. For $c\le1$ the risks must differ. | proved | [blind_trace](../../Statement/ExactTrace.lean#L34) and [indistinguishable](../../Statement/ExactObstruction.lean#L47) |
| I7-L | At $n=M=2$, when $4(k+2)<d$, some public levels defeat every k-query tree on at least one set of hidden weights for test 1. | proved | [lower](../../Statement/ExactObstruction.lean#L65) |
| I7-R | A fixed nonadaptive plan of $2d$ exact scalar queries independent of the levels recovers the exact frozen risk on the entire finite binary family, including ties and zero weights. | proved | [recoverPlan_correct](../../Statement/ExactObstruction.lean#L38) |

## Model and derivation

2026-12-21. I1.3 sketched a stronger obstruction with fixed reference and hidden level assignments. Here the reference is the average of the two unknown sampled laws. This choice permits arbitrary normalized one-observation function queries and explicit finite realizations, and makes the hidden weights enter linearly. The reference distribution has no separate public description. The alphabet, the number of levels d, and even the error probabilities at all levels may be public. Only access to the hidden weights is through real-valued individual-observation integrals. Each query reads the observation and both true likelihoods relative to the average. Computation between queries and precision are unrestricted. A complex query uses two real queries. A function-valued answer available at all parameter choices is outside the model.

The [decision tree](../../Statement/ExactTrace.lean) has unrestricted real branches and may stop early. Induction follows the branch fixed by the base answer. The current query followed by the inductive list forces the same choices and output. Early stops can pad with zero queries. The theorem states equality of outputs. The proof matches the queries along the executed path. For the hard levels and weights of [I5](I5_construct_07.md), scalar answers are linear by [I6](I6_binary_01.md), so every such list is matched by a second law. The exact risk on this family equals the quadratic form used in I5. At $c=1/2$ the allowed intervals for the common output are disjoint. Indeed its upper endpoint on the base is strictly below half the alternative risk, which is no larger than that alternative's required lower endpoint.

What is lost is the distribution of the observed reliability levels at the resolution needed to control the expected smaller of two error probabilities. Every method in scope must separate the two inputs that lead to disjoint intervals, even when the levels are known. To recover it, query level probabilities $m_i$ and the mass $a_i$ assigned by law zero to bit one at level i. The latter is the integral of the label-zero likelihood times the corresponding indicator. They equal $w_i$ and $w_i r_i$. Compute $\sum_{i,j}\min(a_i m_j,m_i a_j)$. This remains correct at null atoms. The Lean tree implements the two batches. Although this recovery uses the finite witness description, the lower bound bears on any universal solver restricted to these scalar queries. Family-specific recovery is not a proposed general tensorisation.

## Tightness and complexity

F1 meets the finite guarantee. I7-L precludes all methods in scope from meeting that guarantee with a law-independent budget k at fixed n and M. In particular the same limitation applies to evaluating B or the exact power comparison to this guarantee. No growth law, asymptotic exponent failure, or impossibility of recovering the two endpoint sets follows from this fixed-size lower bound. For the original mixture, see X1 and I3 on exponents and both sets of rates. T6 and T2, whose work can depend on a precision or scale parameter, are unaffected. The Fourier transform uses a continuum of scalar frequencies and also survives. An oracle giving readings of densities against a fixed public reference, randomized algorithms, and access to law descriptions are distinct issues. The A6 randomized projection sketch explains why the deterministic qualifier matters.

I7-R uses $2d$ exact integrals and a direct sum using $O(d^2)$ real operations and $O(d)$ registers, with the integrals charged separately. The lower bound is linear in d up to constants for this family. It concerns the number of exact scalar queries, without a bit cost claim. The hard scale depends on d. There is no conclusion that the required work cannot be polynomial in a separately supplied accuracy parameter. For growth substitutions, the obstruction at $n=2$ alone does not furnish a sequence of such bounds along either law.

## Audit and verification

The [A6 audit](A6_exact_01.md) identified that the inequality for arbitrary positive c only ensures distinct risks when c is at most one. The comment at `1d50900` now reflects that condition. No mathematical statement changed. Lean development compilation passed at `ead7c9d`. The [joint replay declaration](../../Statement/ExactObstruction.lean#L79) includes I5 and I6 through its proof terms. Run `bash scripts/verify.sh theorem Statement.ExactObstruction MinimaxTesting.Reliability.obstruction` with the [pinned environment](../ENVIRONMENT.md). Official replay pending. No numerical experiment is used as proof.

## Joint verification on 2026-12-21

**Proved** for I7-T, I7-I, I7-L, I7-R. [Joint type](../../Statement/RateAndOracle.lean) `MinimaxTesting.rateAndOracle` at `f2b5fa1`, target source `4a2bb88`. The intermediate lemmas cited above were checked transitively. The [log](../logs/rate-oracle-f2b5fa1.log) records the invocation `bash scripts/verify.sh theorem Statement.RateAndOracle MinimaxTesting.rateAndOracle` using [pinned versions](../ENVIRONMENT.md), the three permitted axioms, acceptance by the default kernel, independent replay of 33,114 declarations and exit 0. The separate mathematical reviews are [A6](A6_exact_01.md) and [A7](A7_scope_01.md). This supersedes pending checks within that exact scope. Other cost estimates remain informal. Clean validation is separate.
