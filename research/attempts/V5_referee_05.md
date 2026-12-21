# V5 · Referee report on finite precision

Fresh review of [the finite precision manuscript](../manuscripts/precision.md) for [W5](W5_coord_05.md).

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V5_referee_05, V5 |
| Agent and date claimed | precision_referee, 2026-12-21 |
| Starting revision | `3571908`. Manuscript `cce7e0a`, proof source `2c59026`. |
| Exact question and method | Independently reconstruct and challenge the finite precision obstruction and recovery, check all qualifications against the frozen risk, theorem and primary sources. |
| Dependencies and their verification status | [I4](I4_precision_01.md), recorded as proved at `2c59026`. Coordinator owns clean repeat. |

## Claims

This review concerns [W5-P](W5_coord_05.md) and [I4.1–6](I4_precision_01.md). Labels below refer to the existing finite theorems. All rows fix arbitrary $n\ge1$, $M\ge2$ and use one common randomized decision rule, the risk $r$ in the [frozen formulation](../../Statement.lean#L28-L75), and the family in the [manuscript](../manuscripts/precision.md#the-family).

| Claim | Scope | Label | Evidence |
| --- | --- | --- | --- |
| I4.1 | For $0\le t\le1$, $r(t)=(1-1/M)t^n$ and $V_q(t)=tC_q+(1-t)D_q$ for every query. | proved | [Family](../../Statement/Realization.lean#L75-L112) and [query identity](../../Statement/Precision.lean#L110-L140) |
| I4.2–3, Theorem 1 | Finite dependence at the exact zero table rules out a uniformly accurate real answer. At one strict zero table for a readout admitting strict answers everywhere, finite dependence rules out uniform positivity decisions. The same holds at any uniform confidence $p>1/2$ with an independent seed, almost sure finite dependence at that table and measurable positive-output events on all admissible tables. | proved | [Joint result, first four clauses](../../Statement/Precision.lean#L544-L565) |
| I4.4 and I4.6, Theorem 2 | Separating the exact zero table from every real table at fixed $0<t\le1$ requires displacement strictly exceeding tolerance on some query of each determining set. Maximum displacement for queries valued in $[-1,1]$ is $2t$. At $0<t<1$ each closed threshold fails uniformly over interior inputs and admissible real tables under finite dependence at the exact table for $t$. | proved | [Displacement](../../Statement/Precision.lean#L566-L577) and [thresholds](../../Statement/Precision.lean#L584-L592) |
| I4.5, Theorem 3 | Given a zero flag, at $t>0$ halving the tolerance on the blank indicator eventually satisfies the stated test. At every stop and in the immediate zero case, $1-\sqrt{1-r}\le y\le r$ and $1-y\le2(1-r)$ for every admissible real table. | proved | [Recovery](../../Statement/Precision.lean#L578-L583) |

## Attempt history

| Date and revision | Step | Outcome |
| --- | --- | --- |
| 2026-12-21, `3571908` | Submitted scope. | Coordinator published V5 at `0d727db`. |
| 2026-12-21, `cce7e0a` | Independently reconstructed the three results. | Requested explicit oracle restrictions in the abstract and input model, a direct bound at the null blank sample, and a qualification of the deterministic contradiction by correctness at zero. No objection to the Lean statements. |
| 2026-12-21, `8bd6b0e` | Compared changes and reread the proofs. | All four points resolved. The real-reply convention means identity readout. Making that convention explicit would help distinguish raw replies from readouts. |

## Independent audit

**Family and endpoints.** The frozen error for label $i$ is the expectation of $1-K_i$, by pointwise normalization and finite summation. For any common rule, pick a label with $K_i(0^n)\le1/M$. Its error on the singleton alone contributes at least $(1-1/M)t^n$, even at $t=0$. Conditioning on that event at zero would be undefined. The revised proof uses the weight directly. Conversely, assign uniform weights on the all-blank tuple and choose a present private label if one exists, using any fixed choice on inconsistent tuples and an arbitrary fallback otherwise. This is a measurable normalized rule on the whole countable space. Its error has exactly that value for every label.

The uniform reference has mass $t$ at zero and $(1-t)/M$ at each private symbol. Dividing label masses by these reference masses only where positive gives the two displayed likelihood vectors. The union of possible marked atoms over the family is finite. Each real integrand is finite there, regardless of its values elsewhere. At either endpoint the vanishing coefficient removes every term whose likelihood version is arbitrary. Giving the procedure the atom masses themselves or normalized likelihoods under a fixed external reference would change this conclusion about access.

**Finite dependence.** In [the model](../../Statement/Precision.lean#L147-L159) a query includes its positive tolerance, and a table stores an answer symbol per query. Equality of symbols on the finite set matters even for non-injective readouts. For a fixed strict table at $t_0$, each query has slack $s_q=\delta_q-|\operatorname{read}(q,o(q))-V_q(t_0)|>0$. Its symbol remains legal for $|t-t_0|\,|C_q-D_q|<s_q$. A zero slope places no restriction. Intersecting finitely many such intervals still leaves a neighborhood, including for extremely rescaled queries. Keeping the symbol wherever strictly legal and completing the rest by strict answers makes a single table for each $t$. Arbitrary changes off the determining set cannot alter the output. At zero, a correct positivity decision has nonpositive output, while the lower endpoint at every positive input is at least $r/2>0$. No bound on the count of queries is used. The strict-answer condition permits arbitrary dyadic accuracy and range. A fixed finite alphabet fails it for unbounded real targets.

**Randomization.** Fix a deterministic sequence $t_j\downarrow0$ with $t_j>0$. Use the same patched table for every seed at each $j$. The finite set and index of eventual agreement may depend on the seed. Pointwise eventual equality almost surely and the common bound one give convergence of the positive-output probabilities. Only the positive-output events on the fixed tables need be measurable. There is no measurable selection of finite sets to justify. A limit bounded above by $1-p$ and below by $p$ excludes exactly the claimed $p>1/2$ range. A fair coin already achieves $1/2$ for the sign decision.

**Displacement and thresholds.** If every determining entry has $\delta_q\ge t|C_q-D_q|$, the exact zero answers on that set and exact $t$ answers elsewhere form an admissible table at $t$. Equality is allowed, explaining the strict inequality. Bounded queries have $C_q,D_q\in[-1,1]$, and the sign query has values $1,-1$. As a check on interpretation, the midpoint of those two expectations at inputs zero and $t$ fits both tolerance intervals for the sign query as soon as $\delta\ge t$. The manuscript correctly describes $2t$ as displacement from the exact zero table only. At an interior anchor $t$, the exact table is strict. The same output persists on some nearby admissible tables on either side. The predicate $r(u)\le r(t)$ fails to the right, and $r(u)\ge r(t)$ fails to the left. At equality both are true. The zero flag is constant on this restricted domain.

**Recovery.** For real replies with identity readout, $a=z-\delta$ satisfies $a\le t\le a+2\delta$. When $t>0$, any $\delta\le t/(4nM+2)$ guarantees a stop. At any stop $4nM\delta\le a\le t$, so $(t-a)/t\le1/(2nM)$. Bernoulli's inequality bounds the shortfall $r-y$ by $r/(2M)$. Since $1/M\le S=1-r\le1$, one has $\sqrt S/(1+\sqrt S)\ge1/(2M)$ and $S\ge r/(2M)$. These give the two conclusions directly. At $t=0$ the flag gives the exact answer. No uniform stopping bound in $n,M$ follows for arbitrarily small $t$.

### Independent diagnostic

No empirical claim appears in the manuscript. I checked endpoint replies, equality in the stopping condition and interior replies with exact rational arithmetic. The following independent Python diagnostic printed `180` and exited 0. The finite checks have no role in the universal proof.

```python
from fractions import Fraction as F
from itertools import product
count = 0
for n, M in product((1, 2, 3, 9), (2, 5, 33)):
    h = 4*n*M + 2
    for t, s in product((F(1,1024), F(1,10), F(1,3), F(1), F(h, 4096)), (-1,0,1)):
        k = 0
        while True:
            d = F(1, 2**k)
            a = t + s*d - d
            if (h-2)*d <= a:
                break
            assert h*d > t
            k += 1
        r = F(M-1,M)*t**n
        y = F(M-1,M)*a**n
        assert F(2*M-1,2*M)*r <= y <= r and (1-y)**2 <= 1-r and 1-y <= 2*(1-r)
        count += 1
print(count)
```

### Primary literature

* [Feldman, Definition 2.1](https://proceedings.mlr.press/v65/feldman17c/feldman17c.pdf#page=12) gives the bounded statistical query oracle. Apply it to the distribution of the pair consisting of a symbol and its likelihood vector. [Lemma 3.2](https://proceedings.mlr.press/v65/feldman17c/feldman17c.pdf#page=13) uses exact reference replies and strict displacement, and [Theorem 3.9](https://proceedings.mlr.press/v65/feldman17c/feldman17c.pdf#page=15) derives the randomized requirement from a bounded query count. Those arguments give direct precedents for bounded queries of common tolerance. Here each query can request any positive tolerance, and finite dependence is needed only at one table, almost surely in the randomized case.
* [Steinberg, Théry and Thies, Section 2.2, before Example 2.4](https://arxiv.org/pdf/1904.13203#page=13) formulate continuity via finite information determining one output entry. Their [Theorem 2.6](https://arxiv.org/pdf/1904.13203#page=14) gives the equivalence with sequential continuity for naming spaces. The manuscript uses the immediate forward implication locally for a single output and allows uncountable query sets. The patched tables supply coordinatewise eventual equality, and dominated convergence supplies the randomized conclusion.

The finite-information argument and reference simulation have precedents. Neither cited statement directly supplies the frozen minimax realization or its recovery constants. No priority claim is warranted.

## Tightness, cost and recovery scope

Only the finite statements are in this replay. The following scope checks refer to the [I4 comparison and cost discussion](I4_precision_01.md#tightness-and-cost).

| Test | Full mixture | Additive oracle and reveal-family recovery |
| --- | --- | --- |
| Finite | [F1](F1_formal_01.md) gives the required interval. | Without the flag, uniform validity fails at every legal $n,M$ under the specified assumptions. The flag restores the interval on this family. |
| Error exponent | Both lower and upper limits match the risk under exponential and linear growth. | On the family with flag, $r/2\le y\le r$ transfers both limits separately under each law, including exact zeros. |
| Success exponent | The [scalar obstruction](I3_formal_02.md) permits a gap under exponential growth. The linear floor $1/M$ forces both limits to vanish. | On the family with flag, $S\le1-y\le2S$ transfers both limits in exponential growth and yields zero in linear growth. |
| Endpoint rates | Both sets match the risk for each growth law. | On any fixed family array with flag, both comparisons preserve each endpoint under each law, including boundaries. |

Recovery uses one flag and one repeated indicator, one stopping inequality and no optimization. At positive $t$ a sufficient number of calls is $1+\lceil\log_2((4nM+2)/t)\rceil$. This is $O_\gamma(n+\log(1/t))$ in exponential growth and $O_\gamma(\log n+\log(1/t))$ in linear growth for fixed positive rates and large $n$. The [I4 cost estimates](I4_precision_01.md#tightness-and-cost) for dyadic arithmetic are sketches. The manuscript assumes no cost model for real arithmetic, the flag or the underlying integral. The impossibility result leaves exact queries, other descriptions and sampling access outside its scope. It gives no independent asymptotic impossibility or general polynomial complexity verdict.

## Formal verification

I compared the frozen files, checksums, scripts and integrity workflow at `0110369` and `2c59026`. The compared files were unchanged, as were the proof modules from `2c59026` through `8bd6b0e`. The following exact types at `2c59026` use the prefix `MinimaxTesting.` and belong to the combined theorem or its dependencies.

| Claim | Module and exact type |
| --- | --- |
| W5-P | [Statement.Precision, Precision.results](../../Statement/Precision.lean#L544-L592) |
| Family | [Statement.Realization, Realization.reveal_risk](../../Statement/Realization.lean#L75-L76) |
| I4.1 | [Statement.Precision, Precision.reveal_eval](../../Statement/Precision.lean#L110-L111) |
| I4.2 | [Statement.Precision, Precision.no_separation](../../Statement/Precision.lean#L231-L237) |
| I4.2 | [Statement.Precision, Precision.obstruction](../../Statement/Precision.lean#L254-L258) |
| I4.3 | [Statement.Precision, Precision.randomized](../../Statement/Precision.lean#L442-L453) |
| I4.4 | [Statement.Precision, Precision.needed](../../Statement/Precision.lean#L295-L303) |
| I4.4 | [Statement.Precision, Precision.maximal](../../Statement/Precision.lean#L325-L328) |
| I4.6 | [Statement.Precision, Precision.boundary](../../Statement/Precision.lean#L498-L507) |
| I4.5 | [Statement.Precision, Precision.relative_recovery](../../Statement/Precision.lean#L345-L347) |
| I4.5 | [Statement.Precision, Precision.recovery](../../Statement/Precision.lean#L407-L414) |

The [existing log](../logs/precision-2c59026.log) at `2c59026abdf48ffa9f4e25057970fcfa4f5f85b48d460e7bad82024af7020150` records `bash scripts/verify.sh theorem Statement.Precision MinimaxTesting.Precision.results` on [Lean 4.37.0-rc1](../ENVIRONMENT.md), only `propext`, `Classical.choice` and `Quot.sound`, successful Lean and Lean4Lean replays of 28,011 declarations and exit 0. The log lists a modified V3 record and an untracked `Statement/ReliabilitySeparation.lean`. Neither is in the proof imports. This referee checked the source and evidence. The coordinator owns the independent clean repeat.

## Outcome

**Accepted at `8bd6b0e`.** All referee objections resolved. The coordinator's clean repeat at `2c59026` remains separate. [Research avenues](../BOARD.md#research-avenues) involving different law access and general computation remain open.
