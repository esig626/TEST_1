# Independent review of the integrated result

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V16_overviewcheck_01 / V16 |
| Agent and date claimed | overviewcheck, 2026-12-21 |
| Starting revision | 64f369bc52b957869dc80bedd63d87b50154bb4ec0c9b21c2b0e01b56d108cb0 |
| Exact question and method | Independently challenge the integrated result and its maps to Lean revisions, assumptions, primary references and proof evidence. |
| Dependencies and their verification status | W16 in research/RESULTS.md and all formal targets in the verification index. Clean repeats tracked separately. |

## Verdict and history

**Accept [W16](../RESULTS.md) at `492c16728e17110453dbf8983908a45ebc3cab76b0f915b9594b0122e84a7e60` within the stated models.** No outstanding mathematical objection to this overview. The independent clean repeat of Classification was pending in the [index](../VERIFICATION.md) at that revision. The coordinator owns that run and the final decision on the [brief](../BRIEF.md). This review adds no new theorem or numerical premise.

| Date | Revision | Challenge and disposition |
| --- | --- | --- |
| 2026-12-21 | `64f369b`, assignment `1c5caf7` | Compared the frozen problem, board and results with the recorded theorem types. An unscaled boundary sequence identically one would exceed the attainable risk. I requested the eventual factor, endpoint caveat, separate pilot charge, dyadic conventions, explicit oracle quantifiers and the distinction between score and sample gaps. |
| 2026-12-21 | `8b0ea65` | Rechecked all changes, including the three new paper links. The boundary statement now allows isolated points and matches `Realization.Follows`. The pilot and active branch are distinguished. W10 names both targets. The repeat for W10 passed. |
| 2026-12-21 | `492c167` | Confirmed the only further overview change removes a duplicate adverb. Verified the final wording against the claims below. |

## Independent reconstruction

The claim labels apply to the cited formal results in their exact scopes. My derivations and diagnostic checks are review evidence.

**V16-F, proved.** Fix one legal cell. By normalization the risk is the infimum over common kernels of the maximum diagonal error. Separating the attainable errors from the open orthant below that infimum gives a nonnegative, nonzero normal, hence a simplex vector after rescaling. Maximizing weighted success by measurable tie splitting proves the attained dual. For each label, apply Hölder to its selection weight and, separately, to its complement with the laws reversed. Each finite contribution is at most the same mixture's selection probability. The infinite cases contribute zero or negative infinity in their respective directions. This works before summing or taking either supremum.

At the dual minimizing weights, put $b_i=\exp(-D_2(P_i\Vert Q))$ and let $u_i$ be the conditional success of the posterior rule. For positive weights $b_i u_i=w_i$. Cauchy gives $1\le(\sum_i b_i)(\sum_i w_i u_i)\le S\sum_i b_i$ by restricting to the positive support. Every admissible error $e$ has $(1-e)^2\sum_i b_i\le1$. This proves the square-root comparison while retaining all orders and directions in the benchmark.

**V16-T, proved.** I checked the opposite signs of the two phases and the $2\pi$ normalization against [Power.fourierValue](../../Statement/PowerFourier.lean), [Power.explicitCutoff](../../Statement/PowerExplicit.lean) and [orderScore](../../Statement/OrderFourier.lean). A positive weight makes the norm smooth at every finite log vector. The compact cutoff makes the Fourier transform integrable even when the laws have atoms. Independence raises the characteristic function to power $n$. Removing the cutoff first gives the norm of the weighted regularized products. The sum with perturbation one has finite expectation $2^n$ and dominates the regularization limit. Neither zero densities nor singular components invalidate this step.

The pointwise norm lies between the maximum and its product with $M^{1/p}$. Interpolating instead with the coordinate sum, which integrates to one, gives $S\le1-T\le\min(M^{1/p}S,S^{1-1/p})$. The tangent at one gives $T\ge ar$. Since $a\ge3/4$, $S^a\le\sqrt S(1-r/4)$. Applying the two benchmark inequalities separately gives $1-\sqrt{1-B}\le T\le1-(1-B)^2$. This compares optimized values without a claim that $B$ determines $T$.

| Test | Full mixture | Score and challenge |
| --- | --- | --- |
| Every valid $n,M$ | $1-\sqrt S\le B\le r$ | Same bracket for $T$ with the additional $r\sqrt S/4$ margin. |
| Error exponent | Both extended lower and upper limits agree with risk on both grids. | Same for $T$. Zero locations coincide. At positive values the loss in either scaled logarithm is at most $\log(2)/n$. |
| Success exponent | On the exponential grid both limits can be half the optimum. On the linear grid both are zero. | $S\le1-T\le2S$ gives both limits on each grid. Uniform guessing proves the linear floor. |
| Rates | On each grid both endpoint sets agree with risk, boundaries included. | $0\le r-T\le1/(M+2)$ also transfers every real limit and nonconvergence on each grid. |

I challenged the claim about recovering the exponential success exponent by pooling all cells. For $k=\lceil\sqrt M\rceil$ form groups of size at most $k$, the first full. Concentrating the auxiliary on that group and sending the conjugate order down to one forces $1-B\le1/k$. In the sparse reveal array a test for each label accepts its revealed group with probability $1/k$. The mixture sum of these acceptances is at most one, giving the reverse bound. A single rule can allocate at most one total success on blanks plus at most one across the group reveals. In the always-revealed array splitting within each group guarantees $1/k$. Thus precisely the same table permits true exponents $\gamma,\gamma/2$ for every positive exponential rate. The restriction to scalar tables is essential.

**V16-R, proved.** The ceiling preimage is $(M-1,M]$. At $\gamma=1/n$ there is no valid linear cell on row $n$. Eventually every fixed positive rate selects a legal cell. Closed tolerances $1/k$ for all positive integers give the usual limit test, including limits outside $[0,1]$ with empty sets. For any prescribed table value $q$ a blank of probability $q^{1/n}$ and otherwise a private symbol gives risk $q(1-1/M)$ by guessing on the all-blank sample. Select one prescription at each cell using $n^2$. This eventually selects the correct grid for every fixed positive rate, with no uniform starting index asserted. The two tables are fixed across all limits. The endpoint correction in the history also excludes treating the two prescribed cuts as automatic interval thresholds.

At fixed $M$ or along either size sequence, $ar\le T\le r$ gives both reliability tests. For near-certain error intersect the necessary conditions from $ar\le T$ and $1-T\le2S$. Subtraction gives precisely the two gaps in W16. The inclusions persist for sets of valid tail starts, with minima only for nonempty sets. For equality, the same inequalities with $a_k\to1$ force $T_k\to r$ at fixed cell. Passing to the limit in either countable test proves the converse implication, without a finite stopping assertion.

## Precision, access and cost

**V16-P, proved.** Under the enclosure stop $T-y\le2\delta\le r/(4M)$, absorbed by the margin since $\sqrt S\ge1/M$. When $r=0$ the lower endpoint vanishes. One-draw overlaps $o_{ij}$ satisfy $o_{ij}^n/2\le r\le(M-1)\max_{i\ne j}o_{ij}$ by two-label testing and a first-draw maximum-density rule. With a promise a positive maximum is at least four mesh units, so its reading exceeds two. Without a promise, ties at two can conceal three units of true overlap. Quiet risk is strictly below $2^{-n^2-s}$, which proves both tolerance decisions under the stated condition. Replacing a positive such risk by zero changes the exponent only above any fixed truncation eventually.

**V16-C, proved in the charged model.** I followed [DecisionClaims and PathClaims](../../Statement/Resolution.lean) through [Delivered](../../Statement/PathDelivery.lean), [Sound](../../Statement/JointLaw.lean) and [JointGrid](../../Statement/JointGrid.lean). The separate direct comparison to the supplied score matters because an existential approved score alone would be insufficient. The approximate pair mass $A'$ is between half and twice the true pair mass $A\le M^2r$. An error of at most $22A/Q$ and downward correction $44A'/Q$ give a nonnegative deficit at most $110M^2r/Q$ after clipping. Use $r\le2T$ and $Q\ge440M^3$ for the other bounds. Thus $1-y\le2S+r/(4M)\le9S/4$. A rejection cannot pass `Sound`. Summing $2/K$ gives $1/(2L)$, or $1/(2Lm)$ from row $m$ on. This is uniform in the label count before taking any rate path. Fixed admissible replies, one fixed experiment array and a common realization are essential. There is no guarantee conditional on observing a particular output.

| Item | General cell | Exponential grid | Linear grid |
| --- | --- | --- | --- |
| Analytical score | One joint one-draw integral family, two $M$-dimensional integrals, $O(M)$ terms, $M+2$ optimization coordinates and $M+1$ simplex constraints | Dimension and term bound $O(e^{n\gamma})$ | $O_\gamma(n)$ |
| Pilot and cumulative queries | Up to $M(M-1)$ pilots plus $2M(M-1)(d+1)^2+Nn(M-2)\ell(d+2)$ active calls, with depth and digit precision in [execution §2](../manuscripts/execution.md) | At most exponential for fixed auxiliary inputs | Polynomial for fixed auxiliary inputs |
| Work, bits and storage | [ResourceSchedule](../../Statement/ResourceSchedule.lean), [PathCharge](../../Statement/PathCharge.lean) and [Measured](../../Statement/ResourceBounds.lean) give active polynomial schedules in numerical $n,M,b,K,Q$. Pilot readings take $b+1$ bits each. | Exponential upper budget | Polynomial upper budget |

I checked the $M=2$ case where no interior code probes remain. The large alphabet needs only its bit length in the cumulative precision. Forward states track two sums, each bounded by $nd$. The active tape and operand reserves are included even if rejection comes early. Substitute $K,Q,b$ as given in W16, charging an unbounded promised $b_0$ if needed. The cost of the integrals, actual runtime and allocator behavior are external. I read the moment cost comparison as referring to the displayed infinite expansion and explicit truncation and grid schedules.

**V16-I, proved in the three separate oracle models.** In W5 an interior table at zero on the blank family remains valid on any finite trace for small positive blank mass. Almost sure finite dependence then defeats a uniform probability gap above one half over all admissible tables. A privileged exact floor convention is outside this claim. W8 hides atom weights and allows exact adaptive scalar queries. At $4(k+2)<d$ a matching transcript can have risks in ratio strictly below one half, preventing any common square-root answer. W10 gives a public design before the tree and a hidden word law after it. Exact linear replies can agree while the risk gap exceeds $2\cdot5/(4M)$, enough even allowing $|T-r|\le1/M$. [Difficult](../../Statement/AgreementPaths.lean) concerns each sufficiently late cell on each fixed path. The obstructions exclude neither the randomized program nor all coarse deterministic estimates with a scale.

## Primary comparisons and independent checks

I consulted the primary texts directly, cross-checking the [guide](../LITERATURE.md), [A24](A24_chargeaudit_01.md), [A25](A25_gridcheck_01.md), [A26](A26_sourcecheck_01.md), [A27](A27_coverage_01.md) and the [manuscript review register](../BOARD.md#manuscripts-and-final-review).

* [Polyanskiy and Verdú (34)–(35)](https://arxiv.org/pdf/1309.0141v1#page=5) give common-auxiliary binary tests. [Bruno et al. Theorem 1 (5)](https://arxiv.org/pdf/2601.09550v2#page=3) assumes mutual absolute continuity. W1 handles each direction separately.
* [Routtenberg and Tabrikian (21), (27)–(28)](https://arxiv.org/pdf/1005.2880v1#page=7) treat a fixed-prior posterior norm and its maximum limit. [Sason and Verdú (165)–(166)](https://arxiv.org/pdf/1701.01974v5#page=21) give fixed-prior entropy comparisons. [Eberlein et al. Remark 3.1 and Theorem 3.2 (3.3)](https://arxiv.org/pdf/0809.3405v4#page=11) explain the integrability alternative in transform valuation. W16 relies on its own regularization, optimization and simultaneous rate statements.
* [Owen et al. (4)–(6)](https://arxiv.org/pdf/1710.06965v4#page=5) use conditional event proposals. [Cesa-Bianchi et al. Lemma 2 (6)–(7)](https://arxiv.org/pdf/math/0602629v1#page=9) give the multiplicative regret argument. [Heng et al. Appendix A (11)](https://arxiv.org/pdf/2012.03103v1#page=10) condition on a scalar sum. [Saad et al. §4, Algorithm 3](https://arxiv.org/pdf/2003.03830v2#page=5) use strict cumulative lookup. The two-sum proposal, fixed reply perturbations, rejection cap and common confidence event need the additional arguments here.
* [Bhattacharyya et al. Theorem 5](https://arxiv.org/pdf/2502.10527v3#page=4) take two product laws given through their components. That access and target differ from W10. I found no exact integrated statement among these sources. W16 makes no priority claim.

### Diagnostic

I ran the following independently under Python 3.14.10, exit 0. On the private-symbol family with blank mass $t$, symmetry gives $T=t^n(1-M^{-(p-1)/p})$. Integer bisection encloses the root with width $2^{-80}$. All comparisons use exact rationals. These cases challenge the endpoint, margin and confidence arithmetic only.

```python
from fractions import Fraction as F
from math import isqrt
cells=cases=0
budget=F(0)
for m in range(2,25):
    p=m+2
    a=F(p-1,p)
    k=isqrt(m-1)+1
    assert (k-1)**2<m<=k*k
    for n in range(1,10):
        cells+=1
        mesh=F(1,2**((4*m).bit_length()+n*n))
        assert 3*(m-1)*mesh<F(1,2**(n*n))
        budget+=F(2,2*3*n*(n+1)*m*(m+1))
        for t in (0,3*mesh,F(1,k),F(1,2),1):
            u=F(t)**n
            r=u*F(m-1,m)
            S=1-r
            if t==3*mesh: assert 0<r<F(1,2**(n*n))
            lo,hi=0,2**80
            while hi-lo>1:
                j=(lo+hi)//2
                if j**p*m**(p-1)<=2**(80*p):lo=j
                else:hi=j
            low=u*(1-F(hi,2**80))
            high=u*(1-F(lo,2**80))
            assert a*r<=low<=high<=r
            assert (1-low)**2<=S*(1-r/4)**2 and 1-low<=2*S
            y=low-r/(4*m)
            assert (1-y)**2<=S and S<=1-y<=F(9,4)*S
            cases+=1
assert budget==F(9,10)*(F(1,2)-F(1,25))/3 < F(1,6)
print(cells,cases,budget)
```

Output was `207 1035 69/500` for cells, comparisons and the partial failure budget.

## Formal evidence and disposition

The following links give the exact Lean types under `MinimaxTesting`. The [index](../VERIFICATION.md) records all commands, versions and first and repeat logs. I independently parsed the 23 archived theorem runs at `8b0ea65`, including compressed full logs and digests, and checked commands, Git revisions, frozen files against `0110369`, Lean 4.37.0-rc1, `propext`, `Classical.choice`, `Quot.sound`, both kernel acceptance messages, counts and exit 0. All 42 overview and 34 index file links resolved. I compared the local import closures between different first and repeat revisions. For older targets the later public-import wrappers expand back to the same source text. I launched no Lean jobs.

| Claim | Exact type and declaration | Source | First and repeat evidence |
| --- | --- | --- | --- |
| V16-F | [mixtureProof](../../Statement/Formal.lean) | `a0bfb55` | [First](../logs/f1-a0bfb55.log), [repeat](../logs/clean-f1-9b2858b.log) |
| V16-R | [Realization.realize_rates](../../Statement/Realization.lean) | `9b2858b` | [First](../logs/rates-c815492.log), [repeat](../logs/clean-rates-9b2858b.log) |
| V16-T | [Transfer.comparison](../../Statement/Exponents.lean) | `9b2858b` | [First](../logs/comparison-9b2858b.log), [repeat](../logs/clean-comparison-9b2858b.log) |
| V16-T | [Gap.recovery](../../Statement/GapRecovery.lean) | `722fa9d` | [First](../logs/gap-722fa9d.log), [repeat](../logs/clean-gap-722fa9d.log) |
| V16-T,R,P | [FourierTests.synthesis](../../Statement/Synthesis.lean) | `01d1a31` | [First](../logs/synthesis-01d1a31.log), [repeat](../logs/clean-synthesis-01d1a31.log) |
| V16-I | [Precision.results](../../Statement/Precision.lean) | `2c59026` | [First](../logs/precision-2c59026.log), [repeat](../logs/clean-precision-2c59026.log) |
| V16-P | [Experiment.certified](../../Statement/Certified.lean) | `119f6cb` | [First](../logs/certified-18ee791.log), [repeat](../logs/clean-certified-119f6cb.log) |
| V16-R,I | [rateAndOracle](../../Statement/RateAndOracle.lean) | `4a2bb88` | [First](../logs/rate-oracle-f2b5fa1.log), [repeat](../logs/clean-rate-oracle-4a2bb88.log) |
| V16-C | [streaming](../../Statement/Streaming.lean) | `e6d5475` | [First](../logs/streaming-e6d5475.log), [repeat](../logs/clean-streaming-e6d5475.log) |
| V16-I | [costObstruction](../../Statement/CostObstruction.lean) | `e6d5475` | [First](../logs/cost-obstruction-e6d5475.log), [repeat](../logs/clean-cost-obstruction-e6d5475.log) |
| V16-C | [computation](../../Statement/Computation.lean) | `4639118` | [First](../logs/computation-4639118.log), [repeat](../logs/clean-computation-4639118.log) |
| V16-R,P,C | [classification](../../Statement/Classification.lean) with [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) | `c81c698` | [First](../logs/classification-c81c698.log), 55,477 declarations. Repeat pending at reviewed revision. |

The [overview](../RESULTS.md) accurately distinguishes the deterministic analytical answer, the unrestricted pilot's quiet-cell exception and the promised finite numerical guarantee. My editorial objections are closed. Keep the independent repeat and remaining manuscript reviews separate from this verdict.
