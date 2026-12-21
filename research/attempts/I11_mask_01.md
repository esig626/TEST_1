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

For any sample, average the vectors with entries equal to the product mass under i times the weight at i + a over all shifts a. This gives the mass vector divided by M, since the sum of weights is one. The triangle inequality bounds its norm by the average of the norms. Each summand has the original objective after relabeling and permuting the sample coordinatewise. The singleton product expression follows by integrating the frozen product densities over singletons. In particular the argument never divides by a sample mass. F1 identifies the minimum in the maximum case.

Under label i, the blank has probability 1 − ρ. The probability of observing word x and shift u is ρ P(x)/q if i − u belongs to the mask of x, and zero otherwise. For fixed x there are q acceptable shifts for each label and q acceptable labels for each shift. Hence the mean mass is ρ P(x)/M. At positive mass the vector of likelihoods is the mask indicator times M/q, or the all-ones vector on the blank. The summands at zero mass vanish for any finite real query value. The constant blank contribution to the query can be folded into every coefficient since P has total mass one. Translating the observed shift along with the label preserves the mass.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, after d39a2f0 | Direct comparison of singleton masses and cyclic averaging | MaskSymmetry compiles locally | Requires finite alphabet and the stated symmetry | Uniform optimum for all allowed orders, including p = 1 |
| 2026-12-21, after ad85003 | Construct the legal experiment and verify its symmetry, queries and overlap floor | MaskExperiment compiles locally | Intersection formula remains | No support or nonzero-rate hypothesis on P and ρ |

## Tightness and cost

This is a finite witness for the access question in L2. It retains the full simplex in each of the two targets. It makes no change to the weights, orders or directions in the separate frozen mixture converse.

| Test | Full mixture compared with risk | Exact score compared with mixture and risk | Remaining question |
| --- | --- | --- | --- |
| Finite | F1 gives the square-root comparison | X1 gives the same comparison for p = M + 2 | No incompatibility of these intervals follows from I11 |
| Error exponent | F1 preserves both lower and upper limits on the linear and exponential grids | X1 likewise, including zero errors | No exponent obstruction |
| Success exponent | Linear limits vanish, exponential equality can fail by I3 | X1 preserves both lower and upper limits on both grids | No exponent obstruction |
| Both endpoint sets | F1 preserves the sets including boundaries on both grids | X1 likewise | No rate-set obstruction |

Direct enumeration on an alphabet of size d requires d^n samples and O(n M d^n) arithmetic operations, counting roots or real powers as unit operations. This is an identity supporting analysis of witnesses. It fails the computational target. At M = ceil(exp(n γ)) or ceil(n γ), the multiplicative factor n M is respectively O(n exp(n γ)) or O(n²), and d can depend on M. No numerical approximation or computational lower bound is asserted here.

## Impossibility and recovery

L2-D and L2-R ask for particular approximation guarantees in a scalar one-observation oracle model. They also need indistinguishable inputs and a quantitative gap. This attempt addresses the embedding only.

## Independent audit

Pending independent review of the developments and of their interface with L2.

## Formal verification

Versions are those in [the environment](../ENVIRONMENT.md), including Lean 4.37.0-rc1. Development checks use the local one-thread wrapper. An official check for each row uses `bash scripts/verify.sh theorem Statement.<module> MinimaxTesting.Mask.<declaration>` on the corresponding revision.

| Claim | Exact type and source | Revision | Development command and result | Axioms and both kernels | Reviewer |
| --- | --- | --- | --- | --- | --- |
| I11-U | [MaskSymmetry.score_eq](../../Statement/MaskSymmetry.lean) in namespace MinimaxTesting.Mask | ad85003 | `bash .lake/obj MaskSymmetry`, exit 0 | pending | pending |
| I11-Q | [MaskExperiment.row_query](../../Statement/MaskExperiment.lean) in namespace MinimaxTesting.Mask | pending commit | `bash .lake/obj MaskExperiment`, exit 0 | pending | pending |
| I11-Q | [MaskExperiment.row_overlap](../../Statement/MaskExperiment.lean) in namespace MinimaxTesting.Mask | pending commit | `bash .lake/obj MaskExperiment`, exit 0 | pending | pending |
| I11-T | [MaskExperiment.row_score](../../Statement/MaskExperiment.lean) in namespace MinimaxTesting.Mask | pending commit | `bash .lake/obj MaskExperiment`, exit 0 | pending | pending |

## Outcome

Open. Next compute the optimized score through intersections.
