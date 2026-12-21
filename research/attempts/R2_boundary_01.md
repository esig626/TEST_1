# R2. Prescribed boundary behaviour in both growth regimes

[Board](../BOARD.md) · [Verification environment](../ENVIRONMENT.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | R2_boundary_01, R2 |
| Agent and date claimed | boundary, 2026-12-21 |
| Starting revision | `2b40e91840d0133d8b9929b027275c948cc8c8df6cb7175996a2bd3c6bdea801` |
| Exact question and method | Can one array indexed by admissible $(n,M)$ exhibit arbitrary independent positive thresholds $a\le b$ in each regime, with risk tending to zero below $a$, one above $b$, and a prescribed interior value in between, while each distinct endpoint follows an arbitrary sequence up to vanishing error? Compare actual ceiling paths with the paths for each endpoint and apply grid realization. |
| Dependencies and their verification status | [E1/L1](E1_coord_01.md) simultaneous grid realization passed both kernels. [R1](R1_coord_02.md) path separation lemmas were pending at claim time. [Synthesis](../logs/synthesis-01d1a31.log) subsequently passed both kernels. No dependence on a proposed numerical algorithm. |

## Claims

**R2-F, proved.** Fix a finite index set of cuts. For each regime $e$ choose any positive real cut at each index. Assign an arbitrary sequence $u(e,s,n)\in[0,1]$ to each regime and each pattern $s$ of comparisons with its cuts. One family of experiments on $\mathbb N$, indexed by all $n\ge1,M\ge2$, works for every positive rate in both regimes simultaneously. On the growth path for $(e,\gamma)$ use $s_i$ equal to the comparison of $\gamma$ with cut $i$ (less, equal or greater). Then eventually

$$ e_n^\star = u(e,s,n)(1-1/M_n). $$

For every real $r$, risk converges to $r$ iff that sequence does. The onset may depend on the rate and the regime. A finite number of cuts permits arbitrary prescriptions on all the intervening intervals and singleton cuts, including the possibility of no cuts.

**R2-B, proved.** In each regime independently choose $0<a\le b$, $p\in[0,1]$, and two sequences $u,v$ taking values in $[0,1]$, with $u=v$ when $a=b$. One family as above realizes the following sequence $w$ in place of $u(e,s,\cdot)$. The last column gives the exact criterion for every real $r$.

| Positive rate | $w_n$ | Risk tends to $r$ iff |
| --- | --- | --- |
| $\gamma<a$ | $0$ | $r=0$ |
| $\gamma=a$ | $u_n$ | $u_n\to r$ |
| $a<\gamma<b$ | $p$ | $r=p$ |
| $\gamma=b$ | $v_n$ | $v_n\to r$ |
| $b<\gamma$ | $1$ | $r=1$ |

For $p=1/2$ and $a<b$, choosing $u$ constant zero or alternating zero and one controls membership of $a$ in the reliable set. Independently, choosing $v$ constant one or alternating zero and one controls membership of $b$ in the strong converse set. The alternating choices have different even and odd limits, so they give no limit there. These choices make $a$ the supremum of the reliable set and $b$ the infimum of the strong converse set. For arbitrary endpoint prescriptions the table takes precedence. For instance $v_n=0$ can add an isolated reliable rate at $b$. With coincident cuts there is one endpoint and it cannot have two different limits. These applications follow by substitution and the elementary subsequence argument. They have no separate formal declarations.

## Attempt history

2026-12-21, claim published at `203026e`. [E1](E1_coord_01.md) and [L1](L1_coord_01.md) suggested shrinking windows around the cuts. Here the construction compares the exact integer path sizes. At each $(n,M)$ choose the linear regime for $M\le n^2$ and the exponential regime otherwise. This is eventually correct for each fixed positive rate because $n\gamma\le n^2$ eventually and $n^2/\exp(n\gamma)\to0$. Compare $M$ with the ceiling size at each cut in the selected regime. By [R1](../../Statement/RatePaths.lean), strict inequalities between two distinct positive rates are eventually reflected in their integer sizes. Equal rates give the very same integer. Finiteness makes these comparisons eventually correct together.

Apply [exact_range](../../Statement/Realization.lean) to the selected sequence value times $1-1/M$ in each admissible cell. This fixes the family before varying $\gamma$. Each path is eventually admissible. The multiplier is eventually positive and converges to one, so multiplication and division transfer all limits. For R2-B use two cuts and give the lower endpoint priority in an early collision. Coincident cuts have compatible prescribed values.

The finite pattern argument passed the first compiler check. The first two-cut check left two proof obligations. Strict inequality required an explicit proof of disequality, and substituting the upper endpoint had to precede use of the strict lower inequality. Both are fixed. The full local compiler check then passed without diagnostics.

## Tightness and cost

These are realizability results for the frozen minimax risk. No new lower bound or evaluation algorithm is used. [F1](F1_formal_01.md), [X1](X1_coord_01.md), [I3](I3_formal_02.md) and [X2](X2_coord_02.md) treat the separate comparisons.

| Test | Full mixture compared with risk | R2 scope |
| --- | --- | --- |
| Finite accuracy | F1 gives the full two-sided guarantee. | [E1/L1](E1_coord_01.md) realizes each cell in the admissible range. Path identities need only hold eventually. |
| Error exponent | F1 and X1 transfer both lower and upper limits for exponential and linear growth. | The factor in R2-F lies in $[1/2,1]$ on valid cells. Both exponential and linear lower and upper error exponents therefore equal those of $w$, including exact zeros. |
| Success exponent | The exponential comparison may lose a factor of two by I3. For linear growth both lower and upper limits are zero by the guessing floor. | In both regimes the success probability is eventually $1-w_n+w_n/M_n$. This is an exact identity. No further success comparison is needed for R2. |
| Both endpoint limits | F1 and X2 transfer both sets separately under each law. | R2-B gives the full rate table, including both endpoints, independently for exponential and linear growth. |

**R2-X, sketch.** The following exponent consequences of the exact factor are informal. For either lower or upper limit $L$, put $d_n(x)=-\log(x)/n$ with $d_n(0)=+\infty$. Let $g=\gamma$ for exponential growth and $g=0$ for linear growth, the respective limits of $\log(M_n)/n$. For either regime,

$$ L\,d_n(e_n^\star)=L\,d_n(w_n),\qquad L\,d_n(1-e_n^\star)=\min\{g,L\,d_n(1-w_n)\}. $$

The first equality uses the factor in $[1/2,1]$. For the second, success is between $\max(1-w_n,1/M_n)$ and twice that maximum. The additive exponent error is at most $\log(2)/n$, and taking a minimum with a convergent sequence commutes with each lower or upper limit.

The construction uses $k$ cuts per regime and an input sequence for each desired region. Up to $2k+1$ comparison patterns occur along real rates per regime, and the formal input permits values on all $3^k$ patterns. A direct implementation can sort the cuts and choose values only for the $2k+1$ regions, assigning a default to unused patterns. With colliding cuts in an early cell the default is harmless. After sorting with $O(k\log(1+k))$ exact comparisons, one cell needs one regime comparison, $k$ size comparisons and a sequence lookup, using $O(k+1)$ words apart from the sequence input. Computing the sizes for the active regime uses at most $k$ exponential evaluations and $k$ ceiling operations. This assumes exact real operations and provides no bit complexity bound for arbitrary cuts or sequences. The E1/L1 witness takes one $n$th root and specifies a common blank and one label-specific atom per law. Explicit enumeration uses $O(M)$ entries, exponential in $n$ at fixed positive exponential rate and linear in $n$ at fixed positive linear rate. No observation integrals or optimizations are used to specify the witnesses. R2 supplies no procedure for extracting a region prescription from arbitrary given laws and no computational lower bound.

## Independent audit and formal verification

The exact joint type is [Statement.Boundary, lines 116–132](../../Statement/Boundary.lean#L116-L132), using [Follows](../../Statement/Boundary.lean#L15-L19), [side](../../Statement/Boundary.lean#L62-L64), and [size](../../Statement/RatePaths.lean#L10-L12). Its first conjunct is R2-F and its second is R2-B. The proof also checks the helper `prescribe_regions`. Source revision `b8d20b3ecd6f08becc0450c131a14350a6cb3ffd82746c3f616da251168fd50a`. Lean 4.37.0-rc1, Mathlib `31ce06ea`. Development check `bash .lake/obj Boundary` on the Pi produced no output and exited 0. Replicate the transitive axiom audit and both kernel checks with

```bash
bash scripts/verify.sh theorem Statement.Boundary MinimaxTesting.Realization.boundary
```

Axiom list, both kernel results, official log and independent audit pending. The reviewer should challenge the order of quantifiers, collisions between regimes, the equal-cut case and the scope of the threshold interpretation. No computational experiment is evidence for these claims.

## Outcome

Compiler accepted R2-F and R2-B. The next steps are the coordinator's replay and an independent review. R2-X has no separate Lean statement. This extends [R1](R1_coord_02.md) from selected paths to the entire continuum for finite partitions. Arbitrary uncountable prescriptions and the evaluation of arbitrary input laws remain outside this result.

## Joint verification on 2026-12-21

**Proved** for R2-F, R2-B. [Joint type](../../Statement/RateAndOracle.lean) `MinimaxTesting.rateAndOracle` at `f2b5fa1`, target source `4a2bb88`. The intermediate lemmas cited above were checked transitively. The [log](../logs/rate-oracle-f2b5fa1.log) records the invocation `bash scripts/verify.sh theorem Statement.RateAndOracle MinimaxTesting.rateAndOracle` using [pinned versions](../ENVIRONMENT.md), the three permitted axioms, acceptance by the default kernel, independent replay of 33,114 declarations and exit 0. The separate mathematical reviews are [A6](A6_exact_01.md) and [A7](A7_scope_01.md). This supersedes pending checks within that exact scope. Other cost estimates remain informal. Clean validation is separate.
