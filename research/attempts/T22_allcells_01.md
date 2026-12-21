# Attempt record


## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T22_allcells_01 / T22 |
| Agent and date claimed | allcells, 2026-12-21 |
| Starting revision | f292712f12fbc490e6aea6d3548ec7e9fab2cfd46545b5217eafc90d19a8b38f |
| Exact question and method | Turn per-cell failure at most 2/K into one simultaneous event for every sample size and label count, including both growth laws and every positive real rate. Prove the measure bound without cross-cell independence. |
| Dependencies and their verification status | T19, T21 cell guarantees. FourierTests and Synthesis for all tests. |

## Claims

All new results below remain **sketch** pending independent audit, axiom checks and both replays. The [joint Lean type](../../Statement/AllCellsTests.lean#L130-L148) includes T22-P, T22-F and T22-G under the assumptions below. The confidence theorem uses only the probability hypotheses. Instantiating them from the finite sampler is a separate step.

### T22-P. Confidence for the full array

Fix a probability space $(\Omega,\mathcal F,P)$ and an integer $L\ge1$. Both dimensions of the array are integer valued. Suppose for each $n\ge1$ and $M\ge2$ that the failure set $F_{nM}\subseteq\Omega$ has outer probability at most $2/K$, where
$$K=K(L,n,M)=2Ln(n+1)M(M+1).$$
No assumptions are made at other indices. No cross-cell independence is required. For each integer $d\ge1$, $e\ge2$,
$$P^*\left(\bigcup_{n\ge d,M\ge e}F_{nM}\right)\le \frac1{Lde}.$$
Indeed, each finite sum of $a/(k(k+1))$ from $k=d$ through $d+j-1$ equals $a/d-a/(d+j)$. For nonnegative $a$, countable subadditivity and the supremum of nonnegative partial sums bound the union by $a/d$. Apply this first in $M$, then in $n$. The set complementary to a measurable hull of the union at $(d,e)=(1,2)$ is measurable, avoids all failures and has probability at least $1-1/(2L)\ge1-1/L$. As $d$ increases with $e=2$, the outer probability bound tends to zero. The set on which no row cutoff works is contained in every such tail union. Hence almost surely some finite cutoff works for all later $n$ and all $M\ge2$.

### T22-F. Finite bounds and sample sets

Add real arrays $r,b$ indexed by $n,M$ and outputs $y_{nM}(\omega)$. Require [Approved](../../Statement/ScorePrecision.lean#L12-L13) whenever $\omega\notin F_{nM}$ at a valid cell. This means there is a [Cell](../../Statement/FourierTests.lean#L36-L39) with the frozen risk $r$, full optimized mixture $b$ and exact Fourier score $t$ such that $0\le t-y\le r/(4M)$. The existential certificate does not require a unique witness. Experiments and spaces may vary by cell. The same $r,b,y(\omega)$ arrays are used at every rate and under both laws.

Define $c_M=1-1/(M+2)-1/(4M)\ge5/8$. On the measurable event in T22-P, at every valid cell the [bounds](../../Statement/AllCellsTests.lean#L30-L53) hold. The existing margin gives $1-\sqrt{1-r}\le y\le r$, so $0\le y\le1$. The corresponding inequalities for $b$ give $1-\sqrt{1-b}\le y\le1-(1-b)^2$. From $t\ge(1-1/(M+2))r$ one gets $y\ge c_M r$. Since $1-t\le 2(1-r)$ and $r/(4M)\le(1-r)/4$ by the uniform success floor, $1-y\le(9/4)(1-r)$.

For any label counts $m(n)$ restrict sets to $n\ge1$, $M=m(n)\ge2$. For every $0<\varepsilon<1$ the [sample sets](../../Statement/AllCellsTests.lean#L55-L80) satisfy
$$
\{y\le c_M\varepsilon\}\subseteq\{r\le\varepsilon\}\subseteq\{y\le\varepsilon\},\qquad
\{y\ge1-\varepsilon\}\subseteq\{r\ge1-\varepsilon\}
\subseteq\{y\ge\max(c_M(1-\varepsilon),1-9\varepsilon/4)\}.
$$
These inclusions also hold after taking valid indices from which every later valid index belongs to the set. They allow empty sets, ties, and nonmonotone risks. For $\varepsilon\in[0,1]$, [thresholds](../../Statement/Exponents.lean) also gives the square-root tests for $b$ and $y$ separately.

### T22-G. Both laws and every positive rate

[BothGrids](../../Statement/AllCellsTests.lean#L113-L125) holds on the preceding event and also almost surely, including when a finite number of early rows has failures. For each $\gamma>0$ both $m(n)=\lceil\exp(n\gamma)\rceil$ and $m(n)=\lceil n\gamma\rceil$ diverge. Apply [precision_limits](../../Statement/ScorePrecision.lean) on the eventually valid rows. For every real $a$, convergence of $y$ to $a$ is equivalent to convergence of $r$ to $a$ by $0\le r-y\le1-c_{m(n)}\to0$. The almost sure quantifier is outside both the rate and law quantifiers. This uses one cutoff for the rows, with no uncountable union of null sets.

| Test | Full optimized mixture $b$ against $r$ | Approved $y$ against $r$ and $b$ |
| --- | --- | --- |
| All finite cells | F1 gives the square-root comparison. | T22-F applies jointly with the stated confidence. |
| Error exponent | For both exponential and linear growth the lower and upper limits match those of $r$. | T22-G gives the same two equalities for $y$ on both grids, hence also agreement with $b$. Exact zeros use positive infinity. |
| Success exponent | [I3](I3_formal_02.md) demonstrates a possible factor-two loss under exponential growth. The floor $1/M$ forces zero exponents under linear growth. | Both lower and upper limits of the normalized negative logs of $1-y$ and $1-r$ agree for both laws. No general equality with the mixture success exponent is asserted. |
| Rates and boundaries | For each law the two sets for limits zero and one coincide with those of $r$. | Both sets agree pointwise in $\gamma$ for $y,r,b$ under each law, including boundary membership. No interval assumption is needed. |

### T22-C. Cost of allocating confidence

This cost accounting is a sketch outside the Lean type. The confidence allocation takes a constant number of integer multiplications and additions per requested cell with $O(1+\log L+\log n+\log M)$ bits per operand. It adds no law queries, optimization variables or constraints. It does not require evaluating cells other than those requested. It gives no finite procedure that computes infinitely many outputs.

For the [T19](T19_coord_13.md) choice $Q=440M^3$, $N=M^2Q^3+2KQ^2$ and [T21](T21_coord_14.md) cap $R=1+\lfloor\log_2(KN(2n+2))\rfloor$, the substitutions for fixed $\gamma>0$ are as follows.

| Quantity | General | Exponential | Linear |
| --- | --- | --- | --- |
| $K$ | $\Theta(Ln^2M^2)$ | $\Theta(Ln^2e^{2n\gamma})$ | $\Theta(Ln^4)$ |
| $N$ | $\Theta(M^{11}+Ln^2M^8)$ | $\Theta(e^{11n\gamma}+Ln^2e^{8n\gamma})$ | $\Theta(n^{11}+Ln^{10})$ |
| $R$ | $O(1+\log(LnM))$ | $O(n+\log L)$ | $O(1+\log(Ln))$ |

The scale and query precision, one-observation prefix calls, table storage, optimization and arithmetic charges remain those in T19 and [A13-C](A13_arithmetic_01.md) with this substitution. The positive-scale input may be arbitrarily costly and the separate zero case still needs a certificate. The allocation is polynomial in inverse confidence error, with no claim of logarithmic dependence for $N$.

## History, audit and formal verification

The coordinator published the claim at `78d3c3b`. The initial compile of the telescoping argument needed an explicit unfolding of the real-valued measure. After that correction, both development commands below exited 0 with empty diagnostics on the [pinned setup](../ENVIRONMENT.md), Lean 4.37.0-rc1. No mathematical change was needed.

| Claim | Exact type and declaration in MinimaxTesting.AllCells | Source revision | Local check |
| --- | --- | --- | --- |
| T22-P | [confidence](../../Statement/AllCells.lean#L111-L120) | `3fa3404` | `bash .lake/obj AllCells` |
| T22-P,F,G | [guarantees](../../Statement/AllCellsTests.lean#L150) of type [Guarantees.{u,v}](../../Statement/AllCellsTests.lean#L130-L148) | `54c140f` | `bash .lake/obj AllCellsTests` |

[A15](A15_coupling_01.md) is assigned to the independent review. The axiom audit, both kernel replays, logs and clean repeat remain pending. The joint reproduction command is `bash scripts/verify.sh theorem Statement.AllCellsTests MinimaxTesting.AllCells.guarantees`. To replay the probability result alone use `bash scripts/verify.sh theorem Statement.AllCells MinimaxTesting.AllCells.confidence`.

## Outcome

The result applies to a supplied joint probability space with the specified failure probabilities. No construction of the coupled adaptive tapes, equivalence to the capped recursion, or executable complexity bound is claimed here. A separate application must establish those inputs. No obstruction to other methods is asserted.

## Joint verification on 2026-12-21

**Proved for the mathematical assertions included in [`MinimaxTesting.computation`](../../Statement/Computation.lean#L87) and its [base types](../../Statement/ComputationBase.lean) at `4639118`.** Run `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` with the [pinned tools](../ENVIRONMENT.md). The [full log](../logs/computation-4639118.log) gives the exact revision, frozen hashes, axiom list `[propext, Classical.choice, Quot.sound]`, default kernel acceptance, independent replay of 54,626 declarations and exit 0. This supersedes the pending status for those claims only. Separate time estimates, independent diagnostic examples and conjectures do not acquire proof status. A fresh validation run is queued.
