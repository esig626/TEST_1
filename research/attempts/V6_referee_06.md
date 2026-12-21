# V6 · Referee report on finite certificates

**Accepted at `84f8552`.** The [manuscript](../manuscripts/certificates.md) establishes a finite certificate conditional on the specified information. The coordinator owns clean validation of the sources. This report records independent mathematical and scope review.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V6_referee_06 / V6, [W6-C](W6_coord_06.md) |
| Agent and date claimed | referee, 2026-12-21 |
| Starting revision | `f825241ebc496f8af0af816706eac42cb2d64535729f7e26e8c04535f6eef5dc`, claim published at `7af1614` |
| Exact question and method | Check `b5db924` and revisions against the [frozen definitions](../../Statement.lean), [brief](../BRIEF.md), [supplied proof](../reference/mixture_proof.tex), primary sources, and the precise joint declarations. |
| Dependencies and their verification status | [C1](C1_cert_01.md), [T6](T6_coord_03.md), [T7](T7_construct_05.md), [T8](T8_construct_06.md) within `Experiment.certified` and [P1](P1_coord_01.md) within `FourierTests.synthesis`. Both replays recorded below. |

## Claims reviewed

Labels are those of the verified source results. Every row uses arbitrary $n\ge1$, $M\ge2$ and the frozen risk $r$, including coincident or singular laws. The benchmark $B$ retains a common mixture over the full simplex with separate order and direction choices per label. The one-observation mean law is a dominator for the certificate, independent of this optimization.

| Manuscript claim | Label | Exact scope and evidence |
| --- | --- | --- |
| Theorem 1 | proved | For every dominating probability, both off-diagonal zero tests, $B=T=0$ at zero risk, both pair bounds and the stated scale and dyadic implications for every distinct pair and enclosure. [Joint clauses](../../Statement/Certified.lean#L23-L54) and [definitions](../../Statement/Certificate.lean#L23-L34). |
| Theorem 2 | proved | Every such dominator and integer $N>M$ give both relative comparisons. $N\ge4M^2$ gives the size bound, approval, accuracy and direct comparison with $B$. [Joint clauses](../../Statement/Certified.lean#L55-L69). |
| Theorem 3 | proved | Under the mean law, for every $N>M$, $k\in\mathbb N$, $\eta,\rho\ge0$, $p=M+2\le k\eta^p$ and supplied table, the absolute radius holds. The dyadic premise gives a stop. Positive budgets admit suitable parameters. [Count and existence](../../Statement/Certified.lean#L13-L22), [enclosure](../../Statement/Certified.lean#L70-L77), [table and radius](../../Statement/FiniteEvaluation.lean#L15-L31). |
| Score and transfer | proved | For each admissible experiment and dominator the explicit Fourier score equals the optimized power score. Eventual approval along any sequence gives both liminf and limsup comparisons and both endpoint equivalences. [Synthesis](../../Statement/Synthesis.lean#L17-L55). |

## Attempt history

| Date and version | Check | Findings |
| --- | --- | --- |
| 2026-12-21, `b5db924` | Reconstructed the bounds and compared quantifiers. | Diagonal overlaps equal one. The abstract omitted “off-diagonal” and risked implying necessity of the precision scale. Approval lacked a definition. The transfer paragraph referred to rule attainment and left the eventual hypothesis implicit. |
| 2026-12-21, `cda3e5e` | Rechecked abstract, [Cell](../../Statement/FourierTests.lean#L39-L42), [Approved](../../Statement/ScorePrecision.lean#L12-L13) and transfer. | All four points resolved. A further issue remained in the map, which grouped the separate synthesis replay into the certificate dependency graph. |
| 2026-12-21, `84f8552` | Compared the final change and checked source identity, links and both logs. | The [map](../manuscripts/certificates.md#verification-map) now distinguishes the two declarations correctly. No remaining objection to the claims or displayed constants. |

## Independent audit

**Risk, zero case and scale.** At each sample $K_i+K_j\le1$ for $i\ne j$. Thus the sum of the two conditional errors integrated under their respective laws is at least the overlap $D$ of the product densities. This yields $D\le2r$ even for an infimum. The pointwise product of minima is bounded by the minimum of products, giving $d_{ij}^n\le D$. The integral of the square root of the product of the two densities equals $A_{ij}^n$ by independence. Cauchy–Schwarz on the square roots of the minimum and maximum gives $A_{ij}^{2n}\le D(2-D)$, hence the claimed root lower bound. Conversely, choosing the first maximum likelihood label on just the first observation bounds each label error by its row sum of $d_{ij}$. The analogous rule on the sample bounds errors by row sums of $D_{ij}\le A_{ij}^n$. Finite tie breaking is measurable. These arguments give both zero equivalences. The verified finite comparisons then force $B=T=0$.

From $y\ge T-2\delta\ge r/2-2\delta$ the scale inequality yields $y\ge8M\delta$, including equality. Also $y\le T\le r$, so $T-y\le 2\delta\le r/(4M)$. The dyadic conditions give $(16M+4)\delta\le 2^{-bn}/2\le L_{ij}$. At zero risk positive radius cannot pass. An overlapping pair supplies a sufficient precision scale. Obtaining a certified positive lower bound on that overlap, or detecting zero, remains a separate input issue.

**Rounding.** The floor denominator is at least $N-M>0$ and the ceiling denominator at most $N+M$. Both roundings preserve zero coordinates. The norm comparison applies pointwise after multiplying by likelihoods. For the deficit $\|x\|_1-\|x\|_p$ on nonnegative vectors the triangle inequality bounds the norm increase by the sum of any nonnegative increment. Hence the deficit is monotone and homogeneous. Its integral is $1-F(w)$ on the simplex. Taking infimum for the norm and supremum for the deficit gives the two stated factors without requiring attainment. At $N\ge4M^2$, $0\le T-Y\le MT/(N+M)\le r/(4M)$. The comparisons with $B$ follow from $B\le r$ and $(1-B)^2\le1-r$. Grid cardinality is an upper bound since many count vectors normalize to one point.

**Root, slots and perturbations.** With $s=\sum_i(w_i\prod_a g_i(x_a))^p$, $0\le s\le1$ and $Cs^{1/p}$ equals the original norm almost everywhere. The common bound on the densities holds simultaneously across the finitely many labels and sample coordinates. For $q=s^{1/p}$ and $0\le x\le q$ we have
$$
(q-x)^p\le s-x^p\le p(q-x).
$$
The upper bound keeps the iterates below $q$ and increasing. Residuals decrease, so $k(s-P_k^p)\le pP_k\le p$. The hypothesis forces $k>0$ and $\eta>0$, then the lower bound gives root error at most $\eta$. For degree $j$ the ordered-string expansion keeps multiplicities, including the singleton empty product. Independence gives one scalar moment raised to $n$ for each string. Their weight sum is $(\sum_i w_i^p)^j\le1$. The true and supplied entries lie in $[0,1]$ and differ by at most $\rho$. The power error is therefore bounded by $n\rho$ even for entries that do not jointly represent moments of a single law. Signed coefficients cost $H$ after absolute values. The uniform error survives the finite minimum and scales by $C$. The remaining grid error is at most $M/(N-M)$. For target $\tau>0$, take $N>M+2M/\tau$, $\eta=\tau/(4C)$, $k>p/\eta^p$ and finally $\rho=\eta/(Hn+1)$. This ordering avoids assuming a coefficient bound before the polynomial is chosen.

**Transfer.** A witness for approval may be a different experiment matching $(n,M,r,B)$. All comparisons needed for the margin depend on these values. Write $S=1-r\ge1/M$ by blind guessing. The score margin $\sqrt S\,r/4$ absorbs $r/(4M)$, and $1-y\le2S+r/(4M)\le3S$. For each path the pointwise guarantees eventually give $r/2\le y\le r$ and $S\le1-y\le3S$. Eventually the zero locations agree and elsewhere scaled logarithms differ by at most $(\log 2)/n$ or $(\log 3)/n$. This agrees with the extended [decay and matching definitions](../../Statement/Exponents.lean#L16-L22).

### Independent diagnostic

The manuscript contains no reported numerical measurement. I checked signs, empty slots, repeated labels, zero weights and clipped perturbations for $p=4,k=2$, using exact rational arithmetic. The direct polynomial integral serves only as an independent check. Python printed `144` and exited 0. These cases do not establish the theorem.

```python
from fractions import Fraction as F
from itertools import product
from math import prod
mu = (F(1,3), F(2,3))
g = ((F(2,3), F(1,6)), (0, F(1,2)))
a = (0, F(1,2), 0, 0, -F(1,1024))
rho = F(1,1024)
slots = {}
for j in range(5):
    for c in product(range(2), repeat=j):
        slots[c] = sum(mu[x]*prod(g[i][x]**4 for i in c) for x in range(2))
assert len(slots) == 31 and slots[()] == 1
count = 0
for n in (1,2,3):
    for u,v in product(range(4), repeat=2):
        t = F(u,u+v) if u+v else F(1,2)
        w = (t, 1-t)
        direct = 0
        for xs in product(range(2), repeat=n):
            s = sum((w[i]*prod(g[i][x] for x in xs))**4 for i in range(2))
            direct += prod(mu[x] for x in xs)*(s/4 + (s-(s/4)**4)/4)
        for sign in (-1,0,1):
            val = sum(a[len(c)]*prod(w[i]**4 for i in c)*
                      max(0,min(1,m+sign*rho))**n for c,m in slots.items())
            assert abs(direct-val) <= abs(sign)*sum(map(abs,a))*n*rho
            count += 1
print(count)
```

### Primary sources

* [Sason, Proposition 1, equation (8)](https://arxiv.org/pdf/1403.7164#page=3) gives the affinity bounds in discrete notation. Substituting total variation $1-D$ and product affinity $A^n$ yields the two inequalities here. [Sason and Verdú, Remark 15, equation (124)](https://arxiv.org/pdf/1701.01974#page=16) give the corresponding equiprobable binary error lower bound. The minimax application follows by considering any pair and bounding its average error by the largest error.
* For a fixed weight vector, [Sason and Verdú, Definition 3, equations (14)–(15)](https://arxiv.org/pdf/1701.01974#page=5) identify the expected posterior norm in Arimoto conditional entropy. Cancellation of the mixture density gives $F(w)$, with zero contribution on a null part of the mixture. The frozen experiment imposes no prior.
* [De Klerk, Laurent, Sun and Vera, Theorem 5](https://arxiv.org/pdf/1510.01163#page=5) bound the additive error for polynomial optimization on a fixed-denominator simplex grid. The two multiplicative comparisons here use variable denominators and the integrated norm and its deficit. Neither this theorem nor the preceding entropy results state the complete finite stopping certificate. I make no priority claim.

## Tightness and cost

| Test | Full mixture | Approved outputs |
| --- | --- | --- |
| Finite | [F1](F1_formal_01.md) gives $1-\sqrt{1-r}\le B\le r$. | Same interval, plus $S\le1-y\le3S$. |
| Error exponents | Both limits agree with those of $r$ for exponential growth and for linear growth. | Both agree separately in both regimes, including zeros. |
| Success exponents | Exponential growth permits a gap by [I3](I3_formal_02.md). Linear growth forces both limits to zero by $S\ge1/M$. | Both limits agree with those of $S$ for exponential growth and are zero for linear growth. |
| Rate sets | Both endpoint sets agree with those of $r$ for each law. | Same conclusion under eventual approval for each path, with the same fixed array and all boundary points included in the tests. |

The raw input has $\sum_{j=0}^D M^j$ slots and the search at most $(N+1)^M$ weights, each of dimension $M$. With exponential growth these counts use $M=\lceil e^{n\gamma}\rceil$, giving $\sum_j\lceil e^{n\gamma}\rceil^j$ slots and at most $(N+1)^{\lceil e^{n\gamma}\rceil}$ weights. With linear growth replace each ceiling by $\lceil n\gamma\rceil$. The dyadic score tolerance is $2^{-(a+bn)}$, where the smallest admissible $a$ grows linearly in $n$ in the former regime and logarithmically in the latter. There is no uniform bound on $b$. Moment precision also depends on $C,H,n$. Neither the capacity of the oracle to supply these moments nor arithmetic work, memory or polynomial time follows from the count. See [T6](T6_coord_03.md) and [A6](A6_exact_01.md) for the separate cost investigation. The [finite precision obstruction](../manuscripts/precision.md) concerns its own additive oracle. No general computational impossibility follows here.

## Formal verification

Both archived runs used Lean 4.37.0-rc1 and bundled Lean4Lean, with the [pinned dependencies](../ENVIRONMENT.md). Both logs list only `propext`, `Classical.choice` and `Quot.sound` and report acceptance by both kernels. I inspected the logs and sources without running builds.

| Claims and exact Lean type | Source and replication command | Recorded evidence |
| --- | --- | --- |
| Theorems 1–3, [joint type](../../Statement/Certified.lean#L13-L77) | `119f6cb`, `bash scripts/verify.sh theorem Statement.Certified MinimaxTesting.Experiment.certified` | [Excerpt](../logs/certified-18ee791.log), [complete log](../logs/certified-18ee791.log.gz) at `18ee791`, 53,564 declarations, exit 0 |
| Score and transfer, [joint type](../../Statement/Synthesis.lean#L17-L55) | `01d1a31`, `bash scripts/verify.sh theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis` | [Replay](../logs/synthesis-01d1a31.log), 53,521 declarations, exit 0 |

I traced local imports recursively from both roots and compared revision contents with `git diff --name-only`. The 34 certificate source files, including the root and frozen statement, are identical at `119f6cb`, `18ee791` and `84f8552`. The 24 synthesis source files are identical from `01d1a31` to the reviewed revision. The verifier, audit script, checksum list and pinned dependencies also match. The SHA-256 of the decompressed certificate log matches the excerpt. All 16 manuscript link paths resolve. The two original logs list unrelated working changes, so the clean checks remain separate.

## Outcome

I accept [W6-C](W6_coord_06.md) at `84f8552` within the stated input and precision assumptions. No outstanding mathematical or display objection remains. The coordinator should record the clean repeats at `119f6cb` and `01d1a31` before marking the manuscript validated. General evaluation cost and the [broader research question](../BOARD.md#research-avenues) remain open.
