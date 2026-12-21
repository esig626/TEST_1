# I8 · Exact agreement after positive correction

[Shared board](../BOARD.md) · [Research brief](../BRIEF.md) · [Motivating sketch](L2_lit_01.md) · [Independent audit](A7_scope_01.md#i8-follow-up-on-l2-h)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I8_correct_01 / I8 |
| Agent and date claimed | correct, 2026-12-21 |
| Starting revision | `d8aa9a5063c56ae2f51f670ddb89f90de6e10bd503c2124c5f58e1395ebd9870` |
| Exact question and method | On finite alphabets obtain a TV-controlled probability matching every test in a linear subspace from truncated discrepancy bounds. Extend to a finite random family with controlled second moments. |
| Dependencies and their verification status | L2-H motivates the argument. No L2 claim or unproved experiment theorem is used by these declarations. Local Lean checks passed. See below for independent checks. |

## Claims

Let $\Omega$ be finite. For a real vector $A$ on it write $Af=\sum_x A(x)f(x)$ and $A(T)=A1_T$. A probability is a nonnegative vector of sum one. Write $\mathrm{TV}(P,D)=\frac12\sum_x|P(x)-D(x)|$. Let $H$ be any real linear subspace of functions on $\Omega$ and $k=\dim H$. In I8-S and I8-H, $w$ is a probability on a finite index set $\Theta$ and the variance assumption is
$$
\sum_{i\in\Theta}w_i\big((D_i-U)f\big)^2\le\delta U(f^2)
\qquad\text{for every real function }f,\quad\delta\ge0.
$$
It does not assume that the mean of the family equals $U$.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I8-P | For probabilities $U,D$, $c\ge0$, $T\subseteq\Omega$ and $1\in H$, assume $\lvert(D-U)(h1_T)\rvert\le c U\lvert h\rvert$ simultaneously for all $h\in H$. Some probability $P$ has $Ph=Uh$ on $H$ and $\mathrm{TV}(P,D)\le (1-U(T)+2c)/(1+c)$. | sketch | Extend the discrepancy by Hahn–Banach and identify a common submeasure. | Mathlib |
| I8-T | For a strictly positive probability $U$, $k>0$ and $\eta>0$, some $T\subseteq\Omega$ has $1-U(T)\le\eta$ and $U(h^2 1_T)\le(k/\eta)(U\lvert h\rvert)^2$ for every $h\in H$. | sketch | Auerbach basis and truncation. | Mathlib |
| I8-S | For any strictly positive vector $U$, any real vectors $D_i$ satisfying the variance assumption and any $T$, some $i$ with $w_i>0$ has $((D_i-U)(h1_T))^2\le k\delta U(h^2 1_T)$ for every $h\in H$. | sketch | Weighted embedding into Euclidean space, averaging on a basis and Cauchy–Schwarz. | Mathlib |
| I8-H | For a strictly positive probability $U$, probabilities $D_i$ satisfying the variance assumption, $1\in H$ and $\eta>0$, put $c=k\sqrt{\delta/\eta}$. Some $i$ with $w_i>0$ and probability $P$ have $Ph=Uh$ on $H$ and $\mathrm{TV}(P,D_i)\le(\eta+2c)/(1+c)$. | sketch | Apply I8-S to the single set supplied by I8-T and use I8-P. | I8-P, T, S |

**I8-P.** The discrepancy is a linear functional on $H$ bounded above by $h\mapsto cU|h|$. Hahn–Banach extends it to $a$ on the entire space. Testing at each singleton gives $a(x)\le cU(x)$, including coordinates where $U(x)=0$. Set
$$
P(x)=\frac{1_T(x)(D(x)-U(x))+(1+c)U(x)-a(x)}{1+c}.
$$
The reference correction leaves $P(x)\ge 1_T(x)D(x)/(1+c)$. On $H$ the first and last terms cancel. The constant test gives normalization and $D(T)\ge U(T)-c$. The displayed common submeasure of $P$ and $D$ gives $\mathrm{TV}(P,D)\le1-D(T)/(1+c)$.

**I8-T.** The weighted unit ball is closed and bounded in the finite-dimensional ambient supremum norm by $\sum_x U(x)^{-1}$. Maximize the absolute determinant of a tuple of $k$ vectors in that ball. Scaling a given basis provides a positive feasible determinant. Replacing one vector at a time in the maximizing tuple $b$ bounds every coordinate of $h$ by $U|h|$. Consequently $s(x)=\sum_j|b_j(x)|$ satisfies $Us\le k$ and $|h(x)|\le s(x)U|h|$. Use $T=\{s\le k/\eta\}$. Markov's bound controls discarded mass, and multiplication by $U(x)|h(x)|$ followed by summation on $T$ gives I8-T.

**I8-S.** In Euclidean space let $V$ be the image of $h\in H$ under $h\mapsto\sqrt U h1_T$. The variance assumption applied to $v/\sqrt U$ bounds the mean square of $F_i(v)=(D_i-U)(v/\sqrt U)$ by $\delta\|v\|_2^2$. On an orthonormal basis of $V$, sum these bounds and pick one positive-weight index whose sum of squares is at most $\delta\dim V$. Cauchy–Schwarz in those coordinates controls $F_i$ at every $v$ for that same index. This also handles $V=0$. Since $\dim V\le k$, pulling the estimate back to $H$ gives I8-S.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, claim `f72f4d0` | Wrote I8-P. I8-H initially conjectural. | Local Lean elaboration succeeded, source `b5540f9`. | Axiom audit, independent replay and review pending at this step. | Zero reference coordinates are allowed for I8-P. |
| 2026-12-21, `74000b5` | Formalized the determinant optimization and truncation. | I8-T compiled. | Inverse reference masses require strict positivity for this argument. | The retained set works simultaneously over the entire subspace. |
| 2026-12-21, `d62627a` | Formalized selection and combined all three estimates. | I8-S and I8-H compiled. I8-H upgraded to sketch. | The family index is finite, as in the intended permutation application. | The index distribution may have zero weights. The conclusion picks a positive-weight member. |

## Tightness and cost

I8 constructs witnesses conditional on a variance hypothesis. No experiment or numerical converse is defined by these lemmas. The full-mixture entries below refer to [F1](F1_formal_01.md), [I3](I3_formal_02.md) and the [comparison results](X1_coord_01.md). Write $E=e_n^\star$ and $S=1-E$. Both growth laws use the two ceiling grids in the brief for every positive rate, with a fixed array of experiments indexed by cells.

| Test | Full mixture compared with $E$ | I8 scope | Remaining gap |
| --- | --- | --- | --- |
| Finite sample guarantee | $1-\sqrt S\le B\le E$ | No converse value produced. | A full obstruction would need incompatible ranges of admissible answers. |
| Error exponents | Both lower and upper limits agree on exponential and linear grids, including zero risk. | No exponent comparison. | Exact agreement of unary queries alone gives no risk separation. |
| Success exponents | The exponential lower and upper limits can each lose a factor two. Linear lower and upper limits are zero. | No exponent comparison. | Need experiments with different exponents consistent with all replies. |
| Rate sets | Both limits and their boundary membership transfer in both grids. | No rate-set conclusion. | No conclusion about either endpoint or finite sample sets follows from I8. |

For the intended [L2-D](L2_lit_01.md) application, the reference transcript consists of exact one-observation real scalar integrals. The L2-S encoding would make each a constant plus a linear functional of an unknown word law. For a transcript of $m$ replies take their coefficient functions together with 1, so $k\le m+1$. Earlier replies may determine later functions. The proof uses only this fixed span. Exact matching is essential for this application. A nonzero error on even one coordinate could change the transcript.

The following dimensions are conditional bookkeeping for the explicit permutation construction in L2. They describe a possible full table of witnesses, with $N=q^q$, $J=(q!)^q$ and $q$ the largest power of two with $q^8\le M$. The general I8 statements do not constrain alphabet size by $n,M$. For exponential growth $q=\Theta(e^{n\gamma/8})$ and for linear growth $q=\Theta_\gamma(n^{1/8})$.

| Quantity | General $n,M$ | Exponential ceiling | Linear ceiling |
| --- | --- | --- | --- |
| Input size and integrals | $m$ transcript calls, up to $kN$ entries of a basis, $JN$ entries for a fully listed family. No additional integral calls in the existence argument. | $N=\exp(\Theta_\gamma(ne^{n\gamma/8}))$ | $N=\exp(\Theta_\gamma(n^{1/8}\log n))$ |
| Parameters and constraints | For a given $D_i$, matching a basis gives $k$ equalities on $N$ nonnegative masses, including normalization. TV can use $N$ absolute-value upper bounds with two linear inequalities each and one sum constraint. | $2N$ real variables per member with the exponential-grid $N$ above. | $2N$ variables with the linear-grid $N$ above. |
| Work, precision and memory | The existence proof supplies no bit algorithm. The exact scalar model in L2 permits arbitrary real arithmetic and memory. Only explicitly tabulating all $JN$ probabilities would require $JN$ real entries. | $JN=\exp(\Theta_\gamma(ne^{n\gamma/4}))$ entries in this representation. | $JN=\exp(\Theta_\gamma(n^{1/4}\log n))$ entries in this representation. |

These table sizes impose no lower bound on other representations or on the work of a query algorithm.

## Impossibility and recovery

I8-H gives a probability with identical answers close to a selected family member. To exclude an algorithm, one must still verify the variance hypothesis for a concrete family, realize the scalar access model on legal experiments, and prove a target separation that survives the TV perturbation. Neither the perturbation lemma nor exact matching by itself rules out any class of algorithms. Recovery from richer observables and randomized estimation remain open here.

## Independent audit

[A7](A7_scope_01.md#i8-follow-up-on-l2-h) independently derives the correction by a box argument, checks zero coordinates and the empty truncation, and reviews the determinant construction. A7-I8V at `3571908` checks I8-S and I8-H independently by orthogonal projection. No mathematical objection remains to the four types within these scopes. No numerical experiment is used.

## Formal verification

All source links give the exact Lean types, with implicit finite types $\Omega,\Theta$ at arbitrary universes. Use Lean 4.37.0-rc1 and the pinned dependencies. For the sources collected at `d62627ad4b9dca871a2d365960c3ac7ab49e04291a036697ae92ac801bc12638`, the local commands below ran in order from the project root. Each final run returned exit status 0 with empty output. These scripts in the prepared workspace serialize the Lean compiler. The repository verification commands in the table are required separately.

```sh
bash .lake/obj PositiveCorrection
bash .lake/obj PositiveCorrectionBasis
bash .lake/obj PositiveCorrectionVariance
```

| Claim ID | Exact Lean type | Revision, module and declaration | Verification command | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I8-P | [positive_correction](../../Statement/PositiveCorrection.lean#L64-L70) | `b5540f9`, `Statement.PositiveCorrection`, `MinimaxTesting.Correction.positive_correction` | `bash scripts/verify.sh theorem Statement.PositiveCorrection MinimaxTesting.Correction.positive_correction` | Pending | A7 |
| I8-T | [truncate](../../Statement/PositiveCorrectionBasis.lean#L129-L133) | `74000b5`, `Statement.PositiveCorrectionBasis`, `MinimaxTesting.Correction.truncate` | `bash scripts/verify.sh theorem Statement.PositiveCorrectionBasis MinimaxTesting.Correction.truncate` | Pending | A7 |
| I8-S | [select_member](../../Statement/PositiveCorrectionVariance.lean#L65-L72) | `d62627a`, `Statement.PositiveCorrectionVariance`, `MinimaxTesting.Correction.select_member` | `bash scripts/verify.sh theorem Statement.PositiveCorrectionVariance MinimaxTesting.Correction.select_member` | Pending | A7 |
| I8-H | [variance_correction](../../Statement/PositiveCorrectionVariance.lean#L116-L126) | `d62627a`, `Statement.PositiveCorrectionVariance`, `MinimaxTesting.Correction.variance_correction` | `bash scripts/verify.sh theorem Statement.PositiveCorrectionVariance MinimaxTesting.Correction.variance_correction` | Pending | A7 |

## Outcome

At `d62627a` the finite-family version of L2-H has a Lean source with no remaining mathematical premise beyond those displayed. Independent verification remains pending. The next task is to establish the uniform variance estimate in [L2-C](L2_lit_01.md) for the coordinate permutations or to obtain another family with a sufficient second-moment bound. The [board](../BOARD.md#research-avenues) tracks the distinct agreement-count, embedding and precision questions.

## Joint replay update

On 2026-12-21 the [exact conjunct `WordResults`](../../Statement/CostObstruction.lean) of `MinimaxTesting.costObstruction` at `e6d5475` passed `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction` in the [pinned environment](../ENVIRONMENT.md). The [log](../logs/cost-obstruction-e6d5475.log) records the standard three axioms, Lean acceptance, independent Lean4Lean replay of 45,393 declarations and exit 0. **Proved** within the named exported statement and its proof, including the dependencies used there. See [A11](A11_cost_02.md) and the linked earlier independent audits. Separate extrapolations and broader model claims have no such status. In particular the cost obstruction leaves coarser and randomized evaluations open.
