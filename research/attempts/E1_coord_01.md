# E1 coordinator record

[Board](../BOARD.md) · [Verification environment](../ENVIRONMENT.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | E1_coord_01 / E1 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 08cf99231b1c43b89c30c4bd0ffc10c640ebb2ccfcc71c7eca123d589658240f |
| Exact question and method | Determine rate sets via the grid of ceiling cells and realize unrestricted risks. |
| Dependencies and their verification status | No F1 required for realizability. Constructive conditions pending. |

## Claims

* **E1-R, proved.** Given any table u(n,M) in [0,1], there is one family of experiments on ℕ chosen before γ such that for every γ>0 and a∈ℝ its minimax risk at M=⌈exp(nγ)⌉ tends to a iff u on those cells tends to a. The same family works simultaneously for both laws.
* **E1-G, sketch.** The grid test below characterizes rate sets from a table. Sets need not be intervals. The use of the integrated power score as a one-observation criterion still depends on the transform work.

## Attempt history

2026-12-21, branch claim followed by `c815492`. First used the common atom lower bound, then proved attainment via support on the legal product rectangle. An attempted simplification after expanding the measure lost the probability instance needed for the product identity. Applying the identity before expanding the measure fixed it. For eventual path equality, pointwise cancellation fails at small invalid M. Cancelling only on the eventually valid tail fixes this without restricting γ.

## Argument, tightness and cost

At fixed n≥1, M≥2, uniform guessing gives an upper bound 1−1/M. Any law-independent sample atom of mass t forces risk at least t(1−1/M), since some label receives weight at most 1/M there. Give the single observation a blank with probability t^(1/n), and the true index otherwise. Decode an available label and randomize uniformly on the all-blank sample. This attains t(1−1/M) and realizes every admissible finite cell risk. The proof uses the frozen decision rules, including normalization off support. Taking t=u(n,M) changes the table by at most 1/M. Cells with invalid indices have arbitrary dummy values for the sequence, as each path is eventually valid.

Fix an arbitrary array before varying γ. Put I(n,M)=(log(M−1)/n, log M/n] intersected with positive rates. These are exactly the cells for M=⌈exp(nγ)⌉. For any a, take the intersection over integers k≥1 of the union over N≥1 of the intersection over n≥N of the union of cells with |u(n,M)−a|≤1/k. This set describes convergence to a with boundaries included exactly as written. Use a=0 and a=1 separately. The integrated comparison in [X1](X1_coord_01.md) permits the same test at the two endpoints using its error bound. The score still needs efficient evaluation. A path fails to converge if its lower and upper accumulation values differ. When a set is an initial or final interval its endpoint is its supremum or infimum respectively, with membership checked by the same test. The empty and full sets have no interior transition.

For example choose u as a right-continuous step function evaluated at log M/n. The argument approaches γ from above or equals γ. Finitely many arbitrarily placed jumps and intermediate plateaux are possible. To prescribe any value exactly at a jump a>0, overwrite entries with |log M/n−a|≤1/√n. This width eventually exceeds the ceiling error on the path at a, and every other fixed rate is eventually outside that window. Alternating zeros and ones in that window alone forces nonconvergence there. The two regimes can be prescribed independently this way by splitting cells at M=n², eventually below exponential growth and above linear growth. This also excludes any universal threshold. This construction witnesses the scope of the unrestricted question and imposes no structure on the general positive claims.

The realization is an existence result. The cell calculation uses one scalar table lookup and comparisons after M is known. No general method to compute u from the laws is implicit here. See T1, T2 and T3 for separate analytical size and work estimates. No exponent equality follows from the additive 1/M error alone. See X1 for both exponent comparisons.

## Independent audit and formal verification

[A1](A1_audit_01.md) inspected the scope at `c815492`. The [Lean module](../../Statement/Realization.lean) is `Statement.Realization`, namespace `MinimaxTesting.Realization`. The exact types are in the source at that revision. The target `realize_rates` depends on `realize_paths`, `exact_range`, `ceiling`, `reveal_risk` and `common`. Direct Lean compilation succeeded. The requested script is `bash scripts/verify.sh theorem Statement.Realization MinimaxTesting.Realization.realize_rates`. Both kernels accepted 27,196 declarations with only propext, Classical.choice and Quot.sound. [Log with exit 0](../logs/rates-c815492.log). The grid descriptions and boundary examples below need their own formalizations.

## Remaining work

Formalize the grid consequences and use a verified one-observation expression in the rate test. Review the exponential success gap separately.
