# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | R4_coord_26 / R4 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | c01a6910c56b206c94d7fa24a61f291bce637c470339d67cf6191be3cf5358bb |
| Exact question and method | Give a constructive classification of possible limit sets as countable operations on half-open grid intervals, including the joint inverse for both entire continua of rates. |
| Dependencies and their verification status | R3, FourierTests and W4. |

## Claims and history

**R4-I, sketch.** [RateIntervals](../../Statement/RateIntervals.lean) at `67756b5` takes $n\ge1$ and $M\ge2$. For each positive rate the cell is exactly
$$
I_E(n,M)=\left(\frac{\log(M-1)}n,\frac{\log M}n\right],
\qquad
I_L(n,M)=\left(\frac{M-1}n,\frac Mn\right].
$$
The left boundary gives $M-1$, the right boundary gives M. In the first exponential cell the left boundary is zero. Set
$$
D_e(q,x)=\{\gamma>0\}\cap
\bigcap_{k\ge1}\bigcup_{N\ge1}\bigcap_{n\ge N}
\bigcup_{\substack{M\ge2\\|q(n,M)-x|\le1/k}} I_e(n,M).
$$
For any real array q this is precisely the set of rates at which the indicated path tends to x. The proof takes N beyond any invalid prefix. Conversely, for any positive tolerance one integer k has $1/k$ strictly smaller.

**R4-F, sketch.** [RegionFamily](../../Statement/RegionFamily.lean) at `c81c698` applies the preceding construction to the explicit single-observation score of [W4](../manuscripts/fourier.md). For arbitrary experiments at all admissible pairs, with a common universe but possibly different spaces and laws, this recovers the rates for every real limit of the actual minimax error. The criterion uses the entire table for all rates, fixed before the rate is chosen. Invalid entries can be replaced by zero. The first proof attempt confused the upper bound by r with a unit-interval membership statement. The corrected proof uses $0\le T\le r\le1$ and handles all invalid entries explicitly.

**R4-C, sketch.** A joint family of sets $D(e,x)$ for the two growth laws and *all* real x is attainable if and only if there are two tables $q_E,q_L$ of numbers in $[0,1]$ such that $D(e,x)=D_e(q_e,x)$ for every e and x. The sufficient direction uses the [R3](R3_inverse_01.md) construction on one countable observation space. Necessity follows from R4-F for arbitrary spaces. The `Attained` to `Represented` direction for a countable witness can also simply use the bounded risk values as abstract table entries. No risk values are used as computational inputs for R4-F. In particular every joint profile arising on arbitrary measurable spaces is attainable on the natural numbers. Requiring the same q for all x on each grid matters. Arbitrary subsets of the rate domain are not assumed representable.

## Four tests and computational scope

At $x=0$ and $x=1$ these are test 4 on each grid, with actual endpoint membership. The complement of the union over all real x consists of nonconvergent rates. [W7](../manuscripts/boundaries.md) gives independent finite cuts and boundary behavior. [W4](../manuscripts/fourier.md) proves the finite and exponential comparisons, including lower and upper limits with exact zeros. [W3](../manuscripts/mixture-gap.md) separates the scalar mixture success exponent on exponential growth. R3 is a realization result for limits and imposes no equality on its realized exponents.

Each cell uses W4's formula and its O(M) analytical size under the parameterized-integral convention, with M weights and two scalar parameters. Finding a grid interval adds just its two endpoints. At $M=\lceil e^{n\gamma}\rceil$ the size is exponential in n and at $M=\lceil n\gamma\rceil$ it is linear for fixed positive $\gamma$. R4 is a countable set criterion, with no claim of a finite decision algorithm for convergence, boundary membership or the shape of the sets from arbitrary infinite input. T39–40 investigate actual per-cell work and simultaneous confidence separately.

## Independent audit and verification

| Claim | Exact declaration in `MinimaxTesting.Realization` | Status |
| --- | --- | --- |
| R4-I | [`in_cell` and `in_region`](../../Statement/RateIntervals.lean) | Compiled |
| R4-F | [`criterion` and `of_cells`](../../Statement/RegionFamily.lean) | Compiled |
| R4-C | [`attained_iff`](../../Statement/RegionFamily.lean) with [`grid_inverse`](../../Statement/GridInverse.lean) | Compiled |

[A25](A25_gridcheck_01.md) assigned independently. [Classification](../../Statement/Classification.lean) at `c81c698` includes these results and the complete [Resolution](../../Statement/Resolution.lean) type as conjuncts. Use `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification` in the [pinned environment](../ENVIRONMENT.md). The build waiter for Resolution was replaced before acquiring the verification lock. No benchmark, frozen file or check was changed. Both replays pending.

## Classification replay on 2026-12-21

**Proved within the scope of `Regions` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
