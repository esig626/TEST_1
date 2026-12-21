# Attempt record


## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T23_allcells_02 / T23 |
| Agent and date claimed | allcells, 2026-12-21 |
| Starting revision | 5e4516b6b4607b64550fd0765b6cbf9a2db1a52aad1c65d8ce52538ab749546a |
| Exact question and method | Construct a joint probability space for finite output laws at all pairs n,M, suitable for simultaneous confidence with arbitrary dependence. |
| Dependencies and their verification status | T22 event theorem at 54c140f, finite law accuracy a separate hypothesis. |

## Claims and argument

All new claims remain **sketch** pending independent audit, axiom checks and both replays.

**T23-R.** For any $N$ and probability vector $w$ on $\mathrm{Fin}\,N$ there exists a measurable $g:\mathbb R\to\mathrm{Fin}\,N$ such that, with $U$ the restriction of Lebesgue measure to $[0,1)$,
$$U\{x:g(x)\in D\}=\sum_{i\in D} w_i$$
for every subset $D$. A probability vector forces $N>0$. On a finite set of indices of mass $a$, maintain a measurable function selecting only those indices on $[0,a)$, with each fiber there having the assigned mass. Start with a constant on the real line and an empty interval. When inserting a fresh index $j$, keep the old function for $x<a$ and take $j$ otherwise. The new fiber inside $[0,a+w_j)$ is exactly $[a,a+w_j)$, which is empty for zero weight. The old restricted fibers do not change. Finite additivity gives the formula for $D$, including overlapping output values after applying any deterministic output map.

**T23-J.** Given arrays of finite sizes $N_{nM}$ and weights $w_{nM}$ for all natural pairs, choose the maps in T23-R simultaneously. These maps depend only on the weights and index sets. The common input $x$ has law $U$. Each coordinate has the required marginal, with no independence assertion. Invalid cells can always be populated by one dummy outcome. For each positive integer $L$, fixed risk and mixture arrays $r,b$, bad subsets $D_{nM}$ and finite output tables $y_{nM}$ assume [ValidLaw](../../Statement/AllCellsCoupling.lean#L16-L20) at every $n\ge1$, $M\ge2$. This requires
$$
\sum_{i\in D_{nM}}(w_{nM})_i\le\frac{2}{2Ln(n+1)M(M+1)},\qquad
i\notin D_{nM}\Longrightarrow\mathrm{Approved}(n,M,r_{nM},b_{nM},y_{nM}(i)).
$$
Each output $y_{nM}(g_{nM}(x))$ is measurable. T23-R gives precisely the failure probabilities required by [T22](T22_allcells_01.md), with failure defined by membership of $g_{nM}(x)$ in $D_{nM}$. This yields a measurable set of probability at least $1-1/(2L)$ with simultaneous bounds, sample sets and both growth laws at every real positive rate. The asymptotic tests also hold almost surely, with a single exceptional null set for both laws and all rates. The confidence event and null set can depend on the specified data. The full [theorem type](../../Statement/AllCellsCouplingTests.lean#L20-L38) makes the quantifier order explicit.

## Tightness and cost

The array is fixed when comparing rates. For the frozen risk $r$, the full mixture $b$ and output $z$, T23-J carries the following comparisons from T22-F and T22-G.

| Test | Full mixture | Realized outputs |
| --- | --- | --- |
| Finite | The F1 square-root lower bound and upper bound $r$ apply. | On the confidence event $1-\sqrt{1-r}\le z\le r$, $1-\sqrt{1-b}\le z\le1-(1-b)^2$ and $1-z\le9(1-r)/4$. The same event gives the individual and permanent sample-set inclusions of T22-F. |
| Error | Lower and upper exponents agree with $r$ for exponential and linear growth. | Both exponents agree with $r$ for both grids, including zero error. |
| Success | A gap is possible for exponential growth by [I3](I3_formal_02.md). The linear exponents are zero. | Lower and upper exponents of $1-z$ agree with $1-r$ on each grid. |
| Critical rates | The two sets agree with those of $r$ under each growth law. | Both sets agree for $z,r,b$ including endpoint membership. Convergence of $z$ to any fixed real value is equivalent to the same convergence of $r$ on each path. |

**T23-C, sketch outside Lean.** The coupling adds no one-observation queries or optimization variables. It preserves each given finite marginal, including its possibly very large support. An explicit interval table per cell takes $O(N_{nM})$ exact real additions and storage, with $O(N_{nM})$ comparisons for a scan. Under the exponential and linear growth laws respectively, the same expressions use $N_{n,\lceil\exp(n\gamma)\rceil}$ and $N_{n,\lceil n\gamma\rceil}$. There is no uniform size or bit-cost bound for arbitrary finite laws. An exact real uniform input is used for the existence proof. The comparison neither prescribes enumeration in the estimator nor implements the uniform input by a finite bit string. For implementations realizing the same marginals, T22 applies directly to any dependence and retains the per-cell budgets listed in [T22-C](T22_allcells_01.md).

## History and verification

The coordinator published the claim at `5d0d32f`. Finite induction removed the need to build a countably infinite product measure. Replacing a deprecated conditional simplification cleared the only development warning. No failed mathematical steps. The following development checks on [Lean 4.37.0-rc1](../ENVIRONMENT.md) each exited 0 with empty diagnostics.

| Claim | Exact declaration in MinimaxTesting.AllCells | Source revision | Local check |
| --- | --- | --- | --- |
| T23-R | [realize](../../Statement/AllCellsCoupling.lean#L75-L77) | `0d4f21d` | `bash .lake/obj AllCellsCoupling` |
| T23-R,J | [coupling](../../Statement/AllCellsCouplingTests.lean#L40) of type [Coupling.{u}](../../Statement/AllCellsCouplingTests.lean#L20-L38) | `790d112` | `bash .lake/obj AllCellsCouplingTests` |

The joint reproduction command is `bash scripts/verify.sh theorem Statement.AllCellsCouplingTests MinimaxTesting.AllCells.coupling`. The marginal representation alone uses `bash scripts/verify.sh theorem Statement.AllCellsCoupling MinimaxTesting.AllCells.realize`. Independent review, axiom audit, both replays, logs and clean repeat are pending.

## Outcome

The common-space construction handles arbitrary finite output laws. Accuracy and failure control remain per-cell premises. [T24](T24_coord_15.md) addresses the capped terminal laws and [T25](T25_tapes_01.md) the adaptive bit tree. No unconditional implementation or computational obstruction is inferred here.

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
