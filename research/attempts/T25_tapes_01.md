# Attempt record

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [Joint theorem](../../Statement/Tapes.lean#L132)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T25_tapes_01 / T25 |
| Agent and date claimed | tapes, 2026-12-21 |
| Starting revision | 0d4f21d9b38a698baa7357f25919cf283f6da60926bf3f51e3c95d0cba010bf8 |
| Exact question and method | Realize a depth-H adaptive tree of exact integer sampling calls by independent finite fair bits, and prove that its unconditional test probability is the recursive sum with local tape subweights. |
| Dependencies and their verification status | T18 RandomSampler and RandomTree. T21 tape_row uses the same unnormalized subweights. |

## Claims and history

The coordinator published this attempt at `fa3a4a5`. All mathematical claims here remain **sketch** pending independent review, the transitive axiom check and both replays.

### T25-R · sketch · padding and one successful draw

Fix natural numbers $H,B,R$. The uniform tape for an adaptive execution is
$\mathrm{Fin}\ H\to\mathrm{Fin}\ R\to\mathrm{Fin}\ B\to\mathrm{Fin}\ 2$,
of size $2^{HBR}$. A node with $C$ branches fixes weights $w_i\in\mathbb N$, a cumulative table $p$ satisfying T18's `IsPrefix` with $p(C)>0$, and a width $b\le B$. Its input is one block of $R$ trials with $B$ bits each. In every trial use the first $b$ bits. Splitting each trial by `Fin.appendEquiv` identifies the full block bijectively with a block of width $b$ and a block of width $B-b$. Uniform averaging over the second component leaves the first component uniform, including at $R=0$ or $b=0$.

Run `Random.sample` on the restricted block. By T18 either the result is failure or a valid index $i$ with $w_i>0$. The sampler reads at most $BR$ bits. For any $f:\mathrm{Fin}\ C\to\mathbb R$, give failure value zero. Decompose the test into indicators of the distinct successful outputs and sum over all tapes to obtain
$$\frac{1}{2^{BR}}\sum_x f(\operatorname{out}(x))=\sum_i \operatorname{Random.subLaw}(C,p,b,R,i) f(i).$$
Here $x$ ranges over all blocks and $\operatorname{out}(x)$ denotes the actual output including failure. It requires no lower or upper bound on $2^b$ relative to $p(C)$. The approximation result below assumes additional bounds on this width.

2026-12-21. Initial elaboration of T25-R required rewriting the product denominator in the correct order and exposing the projection of the input block. The corrected `bash .lake/obj TapesRow` exited 0 with no diagnostics. No mathematical obstruction arose.

### T25-T · sketch · adaptive histories

Take any output type $Y$ in Lean's `Type`, including infinite types. A leaf of a [tree](../../Statement/Tapes.lean#L12) can occur at any remaining depth. Its output is some $y\in Y$. A nonleaf with $h+1$ blocks remaining fixes a T25-R row and a subtree of depth at most $h$ for each index. Every row can vary with the whole preceding sequence of successful indices. No branch can inspect bits belonging to future rows. $B$ and $R$ are common bounds, and all calls use the same retry cap $R$.

The [execution](../../Statement/Tapes.lean#L18) uses the first block and halts at the first failure, returning a distinguished flag. On success it executes the indicated subtree on the suffix. The recorded bit count adds $b$ times the number of tested trials at each visited node. Every execution uses at most $HBR$ bits by induction. This is a count of the fair bits used, excluding padding and untested trials.

For any $f:Y\to\mathbb R$ extend $f$ by zero on the flag. Define $V_t(f)$ at a leaf to be $f(y)$ and at a node to be
$$V_t(f)=\sum_i \operatorname{Random.subLaw}(C,p,b,R,i)V_{t_i}(f).$$
Then $V_t(f)$ is exactly the mean of that extended test on all $2^{HBR}$ tapes. Indeed, `Fin.consEquiv` splits each full tape into its first block and suffix. Given the first block, the average over suffixes is zero on failure and the child's mean otherwise. Insert the induction hypothesis, then T25-R. An early leaf contributes the same value on every unused suffix. There is no conditioning on a sequence of successes.

For $f$ valued in $[0,1]$, suppose every row satisfies $p(C)\le 2^b\le 2p(C)$. Let $I_t(f)$ be the analogous recursion with normalized weights $w_i/p(C)$. By constructing a corresponding [abstract T18 tree](../../Statement/RandomTree.lean) using `subLaw_spec` at each node, we obtain
$$0\le V_t(f)\le I_t(f)\le 1,\qquad I_t(f)-V_t(f)\le H2^{-R}.$$
Only the comparison to the ideal law requires these width and test restrictions.

### T25-F · sketch · terminal law including the failure atom

For any real test $g$ on the output with a distinguished failure flag $\bot$, take $f(y)=g(y)-g(\bot)$. The unconditional mean of $g$ equals $g(\bot)+V_t(f)$. For a decidable terminal event use its indicator as $g$. The resulting expression is exactly the number of satisfying tapes divided by $2^{HBR}$. In particular the probability of failure is $1-V_t(1)$.

2026-12-21. The T25-T development check at `56cf207` exited 0 without diagnostics. Adding T25-F and the joint target produced one unused simplifier argument. Removed it and repeated `bash .lake/obj Tapes` at source `a293365`, which exited 0 without diagnostics.

## Statistical scope

This is a finite randomness result. Its input is a tree of cumulative tables. There is no new tensorised lower bound and no change to the optimization of the mixture. Each use at a cell $(n,M)$ assumes only the tree's inputs, with no restrictions on experiment sequences across cells. See [F1](F1_formal_01.md), [X1](X1_coord_01.md) and [I3](I3_formal_02.md) for the comparisons in the second column.

| Test | Full mixture versus $e_n^\star$ | T25 contribution and remaining work |
| --- | --- | --- |
| Finite sample | $1-\sqrt{1-e_n^\star}\le B_{\rm mix}\le e_n^\star$ | An ideal good-event probability drops by at most $H2^{-R}$ for the given tree under T25-T's width bounds. Any implication for the risk or sample sets needs a separate estimator theorem. |
| Error exponent | Both lower and upper limits agree on each grid, including exact zeros. | Neither limit follows for a sampled output from its tape law alone on either grid. |
| Success exponent | The exponential grid admits the I3 gap. On the linear grid both lower and upper limits vanish by the success floor $1/M$. | Neither limit is inferred here for sampled estimates on either grid. |
| Rates for both endpoints | The full mixture preserves both rate sets and their boundaries on each grid. | Neither endpoint set nor its boundary follows for estimates on either grid. A simultaneous guarantee requires a separate coupling or summable probability argument. |

### T25-W · sketch · cost and scaling

Assume random access to a fixed exact prefix function at each visited node. Write $C_*$ for the largest branching factor, taking at least 1, and $L=1+\lceil\log_2 C_*\rceil$. T25-T bounds fair bits. The following operation estimates use [T18-W](T18_random_01.md) and are outside the Lean assertions. Given the width bounds, every admissible prefix answer occupies at most $B+1$ bits. At most $HL$ prefix probes are required, including one endpoint per visited node. Apart from preparing the rows and producing the next state, sampling uses $O(H[R(B+1)+L(B+1+L)])$ bit operations with binary arithmetic. The literal tape occupies $HBR$ bits. Generating the required fair bits on demand uses $O(B+L+\log(2+R)+\log(2+H))$ temporary bits for one sampler with counters, excluding tree storage, the adaptive state and any retained query trace. Uniform independence here concerns the law of the tape within a cell.

No single-observation queries, optimization variables or constraints are introduced by the padding argument. An explicit recursion expands up to $\sum_{h=0}^H C_*^h$ tree nodes, and a literal formula averaging the execution uses $2^{HBR}$ tests. The calculation of one realization follows a single path. The theorem imposes no bound on the cost of obtaining row tables or constructing subtrees. It provides no deterministic polynomial evaluation of the sum and no computational obstruction.

As a conditional cost substitution, use [T19](../../Statement/SamplingBudget.lean), [T20](../../Statement/CountsBits.lean) and [T21](../../Statement/CapBudget.lean) for cells with overlap at least $2^{-s}$ for some pair and integer $s\ge 0$, and an integer confidence parameter $K\ge 1$. Write $\ell(m)=\lfloor\log_2 m\rfloor+1$ for $m\ge1$. For label count $m$ define
$$Q=440m^3,\quad J=nQ,\quad A=\ell(Q)+(n+2)\ell(m)+sn,\quad d=JA,\quad P=\ell(6n)+m\ell(d+2)+A,$$
$$B_m=1+n(P+2+m\ell(d+2))+nd\ell(J+1)+(n+2)\ell(m),$$
$$H_m=(2n+2)(m^2Q^3+2KQ^2),\qquad R_m=\ell(KH_m).$$
For the T20 rows one can take $C_*=\max(m^2,(nd+1)^2,(d+1)^2,(d+2)^m)$, and denote the corresponding $L$ by $L_m$. Using $H_m$ calls allows one pair and terminal draw plus two draws per letter per iteration. For fixed $\gamma>0$ let $E=\lceil\exp(n\gamma)\rceil$ and $D=\lceil n\gamma\rceil$, restricting to cells with at least two labels.

| Cost for sampling alone | General $m=M$ | Exponential $m=E$ | Linear $m=D$ |
| --- | --- | --- | --- |
| Depth budget | $O(n(M^{11}+KM^6))$ | $O(n(\exp(11n\gamma)+K\exp(6n\gamma)))$ | $O(n^{12}+Kn^7)$ |
| Fair bits and literal tape storage | $H_MB_MR_M$ | $H_EB_ER_E$ | $H_DB_DR_D$ |
| Prefix probes | $\le H_ML_M$ | $\le H_EL_E$ | $\le H_DL_D$ |
| Added probability loss | $\le 1/K$ | $\le 1/K$ | $\le 1/K$ |

The orders allow $s$ and $K$ to vary. The sampling cost with random access is polynomial in $n,M,s,K$, hence polynomial in $n,s,K$ for the linear grid. The depth alone grows exponentially in $n$ on the exponential grid. Nothing here controls the cost of certifying a positive scale or supplying precision-$P$ cumulative answers.

## Independent audit and verification

All declarations use namespace `MinimaxTesting.Tapes` in the [pinned environment](../ENVIRONMENT.md) with Lean 4.37.0-rc1. Development checks used the Pi's serialized launcher `bash .lake/obj TapesRow` and then `bash .lake/obj Tapes`. The links give the exact Lean types.

| Claim | Module and declarations | Source revision | Development check |
| --- | --- | --- | --- |
| T25-R | [TapesRow](../../Statement/TapesRow.lean) · `size`, `split_mean`, `cut_mean`, `call_spec`, `row_mean` | `b07014c` | exit 0 |
| T25-T | [Tapes](../../Statement/Tapes.lean#L29) · `run_bits`, `suffix_mean`, `run_mean`, `realizes`, `run_bound` | `56cf207` | exit 0 |
| T25-F | [Tapes](../../Statement/Tapes.lean#L107) · `terminal_mean`, `terminal_count` | `a293365` | exit 0 |
| Joint | [Tapes](../../Statement/Tapes.lean#L132) · `Guarantees`, `guarantees` | `a293365` | exit 0 |

Pending independent review and verification at `a293365`. No numerical evidence is used. In a clean checkout run

```bash
bash scripts/verify.sh theorem Statement.Tapes MinimaxTesting.Tapes.guarantees
```

Record independent derivation, transitive axioms, both checker results, log and exit status when available. Check in particular that a node cannot select its row after seeing its own block and that rejection is charged on every path. T25-W is outside the replay.

## Handover

The coordinator is instantiating [T25-T](../../Statement/Tapes.lean#L59) with the concrete sampler. For each positive row use [T21's tape identity](../../Statement/CapRows.lean) to relate the retained weight to the actual branch count. Handle zero-mass branches explicitly. Then compare the resulting terminal law to [T24](T24_coord_15.md). Keep the construction cost and any implementation of the prefix oracle separate from the abstract tape theorem.

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
