# I11. Cyclic mask experiments

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [L2-S](L2_lit_01.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I11_mask_01 / I11 |
| Agent and date claimed | mask, 2026-12-21 |
| Starting revision | 8bd6b0e067f70f989566395cc39405d635bfaa1cd1c1f66e59b27be72fb838a2 |
| Claim published | d39a2f0 |
| Exact question and method | Prove the finite transitive mask part of L2-S for the unrestricted risk and optimized score, including uniform optimality. |
| Dependencies and their verification status | L2-S sketch, F1 and X1 verified. I8–I10 are independent prerequisites for a later lower bound. |

## Claims

The order parameter p is zero for the maximum and any real p ≥ 1 for the power norm. In the former case the target is the original minimax risk. In the latter it is the power converse at the mean of the one-observation laws. The point p = M + 2 is included. Every new claim remains a sketch pending independent audit and replay.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I11-U | For every finite measurable alphabet with measurable singletons, legal n and M and experiment admitting a permutation of the alphabet implementing each cyclic shift of labels, both targets are one minus the sum over samples of the norm of the vector of sample masses divided by M. | sketch | [score_eq](../../Statement/MaskSymmetry.lean), with flat_min minimizing over the full simplex | F1 dual, finite Minkowski, meanLaw |
| I11-Q | For any finite word set W with measurable singletons, M ≥ 2, q ≥ 1, n ≥ 1, q-element masks and rate ρ in [0,1], the construction gives a legal experiment for every probability P on W. Every real scalar integral against the mean law, with integrand depending on the observation and its local likelihood vector, is affine in P. Every pairwise overlap is at least 1 − ρ. | sketch | [row_query and row_overlap](../../Statement/MaskExperiment.lean) | Singletons of meanLaw, AC and RN |
| I11-T | For the same experiments, the conclusion of I11-U holds without further assumptions on the masks. | sketch | [row_score](../../Statement/MaskExperiment.lean) | I11-U |
| I11-I | Under I11-Q the deficit is a weighted count of survivors as below. The risk is at least $(1-ρ)^n(1-1/M)$. | sketch | [row_count, risk_floor](../../Statement/MaskIntersection.lean) | I11-T |
| I11-B | If distinct shifts of any two masks have intersection of cardinality ≤ 1, both scores are the finite binomial series below, with arbitrary P, ρ and p as above. | sketch | [score_series, moment_one](../../Statement/MaskExpansion.lean) | I11-I |
| I11-E | For every nonempty finite F of size q, M ≥ 4q⁶ and any ρ in [0,1], the public construction on words F → F is separated as in I11-B and its two-word intersection counts the agreeing positions. | sketch | [words_separated, words_pair, moment_pair](../../Statement/MaskSeries.lean) | Distinct nonzero differences and the count identity |

For any sample, average the vectors with entries equal to the product mass under i times the weight at i + a over all shifts a. This gives the mass vector divided by M, since the sum of weights is one. The triangle inequality bounds its norm by the average of the norms. Each summand has the original objective after relabeling and permuting the sample coordinatewise. The singleton product expression follows by integrating the frozen product densities over singletons. In particular the argument never divides by a sample mass. F1 identifies the minimum in the maximum case.

Under label i, the blank has probability 1 − ρ. The probability of observing word x and shift u is ρ P(x)/q if i − u belongs to the mask of x, and zero otherwise. For fixed x there are q acceptable shifts for each label and q acceptable labels for each shift. Hence the mean mass is ρ P(x)/M. At positive mass the vector of likelihoods is the mask indicator times M/q, or the all-ones vector on the blank. The summands at zero mass vanish for any finite real query value. The constant blank contribution to the query can be folded into every coefficient since P has total mass one. Translating the observed shift along with the label preserves the mass.

For $k$ surviving labels, set $g_0(k)=k-1_{k>0}$ and $g_p(k)=k-k^{1/p}$ at $p≥1$. The mass under each survivor is the product of the factors $1-ρ$ on blanks and $ρ P(x)/q$ on informative observations. The mean over labels sums to one over the sample space. Subtracting the integrated norm therefore leaves $g_p(k)/M$ times the common mass, summed over samples. This expression is nonnegative term by term. Keeping just the all-blank term gives the stated risk floor.

Let $K_l$ count the intersection of l unshifted word masks, for l independent words from P, and $m_l=\mathbb E[g_p(K_l)]$. In particular $m_1=g_p(q)$. The series in I11-B is

$$
(1-ρ)^n\frac{g_p(M)}M+
\sum_{l=1}^{n}{n\choose l}(1-ρ)^{n-l}(ρ/q)^l m_l .
$$

The proof expands the finite product sum by the first coordinate while allowing any initial set of surviving labels. Pascal's identity collects the terms for a given number l of nonblank observations. For l positive any nonconstant tuple of shifts makes the intersection have size zero or one, both contributing zero. Each constant shift gives the same cardinality as for unshifted words. The M choices cancel the reciprocal M. This calculation includes both endpoints of the rate interval.

For I11-E choose $d=q^2$ and number the position-symbol pairs from 0 through $d-1$. The integer code $2d^2 j+j^2$ is less than $2d^3$. Every sum of two codes is below M. Division of that sum by $2d^2$ recovers the sum of the indices and the remainder recovers the sum of their squares. These determine an unordered pair, giving the required distinct differences. Two labels in two shifted masks of distinct shifts would thus be equal. On unshifted words the injectivity of the code identifies the intersection with the agreeing positions. The size requirement holds in L2-S whenever $q≥2$ and $q^8≤M$.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, after d39a2f0 | Direct comparison of singleton masses and cyclic averaging | MaskSymmetry compiles locally | Requires finite alphabet and the stated symmetry | Uniform optimum for all allowed orders, including p = 1 |
| 2026-12-21, after ad85003 | Construct the legal experiment and verify its symmetry, queries and overlap floor | MaskExperiment compiles locally | Intersection formula remains | No support or nonzero-rate hypothesis on P and ρ |
| 2026-12-21, after 7682556 | Subtract the norm from the total mass and retain the all-blank term | MaskIntersection compiles locally | No simplification yet for distinct shifts | Exact counts and a risk floor |
| 2026-12-21, after c812568 | Expand the sum by the number of informative observations and restrict shifts to constant tuples | MaskExpansion compiles locally | Requires separated masks for the restriction | Includes all sample sizes and both endpoints ρ = 0 and ρ = 1 |
| 2026-12-21, after c812568 | Construct masks using unique pair sums and combine all declarations | MaskSeries and MaskResult compile locally | Audit and replay pending | Word realization and two-word intersection identity |

## Tightness and cost

This is a finite witness for the access question in L2. It retains the full simplex in each of the two targets. It makes no change to the weights, orders or directions in the separate frozen mixture converse.

| Test | Full mixture compared with risk | Exact score compared with mixture and risk | Remaining question |
| --- | --- | --- | --- |
| Finite | F1 gives the square-root comparison | X1 gives the same comparison for p = M + 2 | No incompatibility of these intervals follows from I11 |
| Error exponent | F1 preserves both lower and upper limits on the linear and exponential grids | X1 likewise, including zero errors | No exponent obstruction |
| Success exponent | Linear limits vanish, exponential equality can fail by I3 | X1 preserves both lower and upper limits on both grids | No exponent obstruction |
| Both endpoint sets | F1 preserves the sets including boundaries on both grids | X1 likewise | No rate-set obstruction |

These are witness identities. The array can be chosen separately at every admissible $(n,M)$ before taking either ceiling path. For the direct evaluation costs below assume the exact scalar oracle of L2 with a public encoding and ρ. If ρ is positive, one query per word recovers P using the indicator for observing that word, divided by ρ. If ρ is zero the blank term alone suffices. Count real operations, including powers, at unit cost. Direct enumeration on alphabet size $d=1+M q^q$ uses $d^n$ tuples. Computing intersection membership by a scan of the q positions of each word leads to the conservative bounds below. The binomial formula reduces the list of tuples to $\sum_{l=1}^n(q^q)^l$ but also exceeds the computational target. The growth columns use the largest power of two $q≤M^{1/8}$ as in L2-S, at fixed γ.

| Quantity | General n, M | Exponential grid | Linear grid |
| --- | --- | --- | --- |
| Word probabilities, exact calls and stored scalars | $q^q$ | $\exp(O_γ(n e^{nγ/8}))$ | $\exp(O_γ(n^{1/8}\log n))$ |
| Weight optimization | Uniform optimum for these rows | No optimization | No optimization |
| Direct arithmetic with stored P | $O(n M q d^n)$ | $\exp(O_γ(n^2 e^{nγ/8}))$ | $\exp(O_γ(n^{9/8}\log n))$ |
| Working storage with streamed tuples and P table | $O(q^q+M+nq)$ scalar or index slots | $\exp(O_γ(n e^{nγ/8}))$ | $\exp(O_γ(n^{1/8}\log n))$ |

This accounting excludes the internal cost of an exact oracle call. There is no numerical approximation, bit complexity guarantee or computational lower bound here.

## Impossibility and recovery

L2-D and L2-R ask for particular approximation guarantees in a scalar one-observation oracle model. They also need indistinguishable inputs and a quantitative gap. This attempt addresses the embedding only.

## Independent audit

Pending independent review of the developments and of their interface with L2.

## Formal verification

Versions are those in [the environment](../ENVIRONMENT.md), including Lean 4.37.0-rc1. Development checks use the local one-thread wrapper. An official check for each row uses `bash scripts/verify.sh theorem Statement.<module> MinimaxTesting.Mask.<declaration>` on the corresponding revision.

| Claim | Exact type and source | Revision | Development command and result | Axioms and both kernels | Reviewer |
| --- | --- | --- | --- | --- | --- |
| I11-U | [MaskSymmetry.score_eq](../../Statement/MaskSymmetry.lean) in namespace MinimaxTesting.Mask | ad85003 | `bash .lake/obj MaskSymmetry`, exit 0 | pending | pending |
| I11-Q | [MaskExperiment.row_query](../../Statement/MaskExperiment.lean) in namespace MinimaxTesting.Mask | 7682556 | `bash .lake/obj MaskExperiment`, exit 0 | pending | pending |
| I11-Q | [MaskExperiment.row_overlap](../../Statement/MaskExperiment.lean) in namespace MinimaxTesting.Mask | 7682556 | `bash .lake/obj MaskExperiment`, exit 0 | pending | pending |
| I11-T | [MaskExperiment.row_score](../../Statement/MaskExperiment.lean) in namespace MinimaxTesting.Mask | 7682556 | `bash .lake/obj MaskExperiment`, exit 0 | pending | pending |
| I11-I | [MaskIntersection.row_count](../../Statement/MaskIntersection.lean) in namespace MinimaxTesting.Mask | c812568 | `bash .lake/obj MaskIntersection`, exit 0 | pending | pending |
| I11-I | [MaskIntersection.risk_floor](../../Statement/MaskIntersection.lean) in namespace MinimaxTesting.Mask | c812568 | `bash .lake/obj MaskIntersection`, exit 0 | pending | pending |
| I11-B | [MaskExpansion.moment_one](../../Statement/MaskExpansion.lean) in namespace MinimaxTesting.Mask | `b88b12a` | `bash .lake/obj MaskExpansion`, exit 0 | pending | pending |
| I11-B | [MaskExpansion.score_series](../../Statement/MaskExpansion.lean) in namespace MinimaxTesting.Mask | `b88b12a` | `bash .lake/obj MaskExpansion`, exit 0 | pending | pending |
| I11-E | [MaskSeries.words_separated](../../Statement/MaskSeries.lean) in namespace MinimaxTesting.Mask | `b88b12a` | `bash .lake/obj MaskSeries`, exit 0 | pending | pending |
| I11-E | [MaskSeries.words_pair](../../Statement/MaskSeries.lean) in namespace MinimaxTesting.Mask | `b88b12a` | `bash .lake/obj MaskSeries`, exit 0 | pending | pending |
| I11-E | [MaskSeries.moment_pair](../../Statement/MaskSeries.lean) in namespace MinimaxTesting.Mask | `b88b12a` | `bash .lake/obj MaskSeries`, exit 0 | pending | pending |
| I11 joint | [MaskResult.realization](../../Statement/MaskResult.lean) in namespace MinimaxTesting.Mask | `b88b12a` | `bash .lake/obj MaskResult`, exit 0 | pending | pending |

The combined replay command is `bash scripts/verify.sh theorem Statement.MaskResult MinimaxTesting.Mask.realization`. Its type includes the generic cyclic calculation, the legal-experiment query, overlap, risk floor, both formulas for the score, and the word construction. The theorem requires an explicit instance `[NeZero M]` to use the additive group on labels. This follows from the label bound. The score identity requires no strictly positive prior weights and places no restriction on the frozen mixture converse.

## Outcome

Development compilation complete. The I11 claims remain sketches until independent audit, axiom check and both kernel replays. The next checks are the combined target above and the application to the paired agreement witnesses. The affine form fits [I13](I13_agree_03.md) and the exact two-word formula feeds [I14](I14_agree_04.md). The remaining deterministic approximation question is in [L2](L2_lit_01.md).

## Joint replay update

On 2026-12-21 the [exact conjunct `MaskResults`](../../Statement/CostObstruction.lean) of `MinimaxTesting.costObstruction` at `e6d5475` passed `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction` in the [pinned environment](../ENVIRONMENT.md). The [log](../logs/cost-obstruction-e6d5475.log) records the standard three axioms, Lean acceptance, independent Lean4Lean replay of 45,393 declarations and exit 0. **Proved** within the named exported statement and its proof, including the dependencies used there. See [A11](A11_cost_02.md) and the linked earlier independent audits. Separate extrapolations and broader model claims have no such status. In particular the cost obstruction leaves coarser and randomized evaluations open.
