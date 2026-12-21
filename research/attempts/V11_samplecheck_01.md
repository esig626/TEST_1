# Independent review of the sampling and arithmetic manuscript

[Board](../BOARD.md) · [Manuscript](../manuscripts/sampling.md) · [Writing record](W11_samplingpaper_01.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V11_samplecheck_01 / V11 |
| Agent and date claimed | samplecheck, 2026-12-21 |
| Starting revision | 8e3fccd1f2ea0308b331b7dd87591d12ac008d09a9a6fc842a7dc80fffb210f2 |
| Exact question and method | Referee sampling.md at 8e3fccd against the frozen problem, Computation source, prior results and primary literature. |
| Dependencies and their verification status | W11 at 8e3fccd, Computation at 4639118 and its dependencies. |

## Claims and history

This report audits [W11](W11_samplingpaper_01.md) in a fresh context. The labels below refer to formal results in the logs, with an independent coordinator repeat separate from this verdict. The [revised formal record](../manuscripts/sampling.md#formal-record) identifies each local dependency.

| Claim | Quantifiers and exact scope | Label | Dependency |
| --- | --- | --- | --- |
| V11-P | Lemmas 2–3 for all frozen cells, depths $d\ge0$, $0\le\beta\le1$, $\delta\ge0$, pair orderings and fixed real replies satisfying the endpoint and uniform accuracy conditions. The error in either mass or weighted deficit against the common rounded mean is at most $6n(d+2)^M M^{n+2}\delta$. Under (11), $A/2\le A'\le 2A$ and the error against $T_w$ is at most $10\eta A$ for every simplex point. | proved | [SamplingClaims](../../Statement/ComputationBase.lean#L17-L42), [pair_control](../../Statement/RoundedProposal.lean#L59), [proposal_error](../../Statement/ProposalError.lean#L31), Streaming |
| V11-C | Lemma 4 for any ordering, including discarded letters and zero masses. At positive total the pooled law integrates every real test of the decoded vector to $P(\varphi)/A'$. The two-endpoint shortcut uses an ordered pair block. | proved | [Convolution](../../Statement/ComputationBase.lean#L44-L95) |
| V11-S | Lemma 5, Theorem 1 and §6 for a frozen cell with fixed replies. Under (11), (14), global gain nonnegativity and the horizon condition, the failure probability is at most $2/(N\eta^2)$. For each supplied distinct pair with $a_{ij}\ge2^{-b}$ and integer $K\ge1$, the parameters (2) and gain (17) give failure at most $1/K$. For zero off-diagonal overlaps the zero output is good. | proved | [General result](../../Statement/ComputationBase.lean#L96-L116), [specific result](../../Statement/ComputationBase.lean#L118-L140), [good](../../Statement/SamplingRisk.lean#L13-L16) |
| V11-G | Lemmas 6–7 for positive integers $M,Q$, real nonnegative data for the gain comparison and natural numerators with positive denominators for (19)–(20). The mean formula and final bit bound require $N>0$. | proved | [GainGuarantees](../../Statement/GainGuarantees.lean#L11-L61), [AverageGuarantees](../../Statement/GainAverage.lean#L116-L126) |
| V11-R | Lemma 8 for rational masses of positive total, exact integer prefixes and the specified width and cap. Local conditioning requires a positive attempt count. The adaptive bound concerns tests in $[0,1]$ and depth at most $H_0$ under the stated domination and deficit hypotheses. | proved | [Random.Guarantees](../../Statement/RandomResult.lean#L10-L55), [Counts.Guarantees](../../Statement/CountsResult.lean#L13-L25) |
| V11-T | §8 finite implications on good outcomes and exponent and endpoint implications under eventual approval. They apply to every fixed array, every positive rate and each growth grid, skipping invalid cells. | proved | [Synthesis](../../Statement/Synthesis.lean#L17), [Transfer.finite](../../Statement/Transfer.lean#L38), [Gap.recovery](../../Statement/GapRecovery.lean#L84) |

| Date and revision | Review step | Disposition |
| --- | --- | --- |
| 2026-12-21, §1–8 at `8e3fccd` | Read the frozen definition, brief, board, manuscript, source declarations, earlier reviews and logs. Independently derived the estimates, checked cited literature and tried adversarial examples. | Main inequalities and scope supported. Requested clarification of (20), integer thresholds and local tree probabilities, plus two editorial corrections. |
| 2026-12-21, `f7e021a9f2be6220b6472b8568c1db8e7ed95f152c700b856c30dcf48f61d5bd` | Inspected the manuscript diff and rechecked the affected arguments and declarations. | All objections resolved. No cited theorem changed. Referee accepts this revision for W11. |

## Independent reconstruction and attempted disproof

### Input and weight normalization

The law of a sample is the product for one fixed label. The infimum is over common measurable rules normalized at every sample. I checked the full closed simplex, the common product mixture, labelwise order choice and the extended-real conventions in [the frozen definitions](../../Statement.lean#L29-L129). The letter law $\mu$ weights the reference integral only. The role of $B$ is comparison and identification in the approval predicate. The algorithm never selects an order or replaces the mixture.

For (5), choosing a largest unweighted coordinate gives $G_w(z)\le\sum_{j\ne i} w_j z_j\le H(z)$. This also forces the deficit to vanish at $H=0$. At a maximum-likelihood decision, the loss contribution for selecting $j$ under $i$ is bounded by the $i,j$ minimum density. The worst row sum is at most the sum over unordered pairs. Conversely, for any rule the two error integrands for distinct $i,j$ together dominate their minimum density because their two decision coordinates sum to at most one. Summing gives $A\le M(M-1)r$ after the infimum. The attained dual bounds the deficit mean by $r$ because the power norm dominates the maximum. No positivity of individual weights is needed.

### Encoding, perturbation and pairs

A word of slots pulls back to a rectangle of measurable sets, so (6) holds for arbitrary tests on the finite range. Ties go to the first qualifying exponent. At $\beta=0$ a positive digit can itself decode to zero. At $\beta=1$ later qualifying digits can be unreachable. These cases are allowed, even when the prefix correction assigns weight to unreachable digits. If $e_j=a(j)-F(j)$, the corrected numerator increment lies between $q_i$ and $q_i+4\delta$. Thus the new masses are nonnegative and the denominator normalizes their sum. The term $2C\delta q_i$ in the error bound accounts for normalization. Telescoping the product replacements proves (8) for signed bounded tests. Each of the $M^2$ ordered terms uses the same reference expectation after decoding and contributes at most $6nC\delta M^n$ for a unit-interval test times the tilt. This comparison precedes division by any individual pair mass, avoiding instability at nearly empty pairs.

A retained scalar is at least $\beta f_i$ almost everywhere. A discarded factor bounds the original product by $D$ using the other $n-1$ caps. For the deficit, the support of the norm at $w\tilde x$ gives a linear upper bound with coefficients in $[0,w_i]$ and equality at $\tilde x$. This bounds the additive term by $D$ even after summation. Monotonicity follows by taking the support at $wx$ instead. The same product bound costs at most $M^2D$ for the minima. Thus $A'\ge(1-3\eta)A$, $A'\le(1+\eta)A$, and $T_w-V_w\le\eta T_w+D+R$ with $V_w-T_w\le R$, sufficient for (10)–(11).

For a pair-first ordering, the encoded leading digits give block index $(d+2)(k_1+1)+k_2+1$, also when $M=2$ and the suffix has length one as an alphabet. The formula for the block probability telescopes exactly. For arbitrary ordering I reconstructed the probability of each positive path by multiplying the terminal choice, transitions and within-block choices. The factors $D_t$ and $m_k$ cancel, leaving the letter product times the terminal minimum divided by $W_{ij}$. The zero-state assertion follows because every excluded path has zero unnormalized mass. At $\beta=0$ the terminal tilt eliminates the zero-valued positive digits. The two opposite orderings need not yield the same result, so both half weights are essential. The test identity extends to the repeated run by using the conditional continuation as its test. The recursion adds the current cost before advancing, starting at total zero.

### Probability, scale and inference

The pulled support has $w\cdot g=h_{u(w)}$ and $v\cdot g\ge h_{u(v)}\ge h_v-\eta$. Therefore $v\cdot b_t\ge h_v-2\eta$, and $(1-\eta)v\cdot b_t\ge h_v-3\eta$ by $h_v\le1$. Since $\alpha b_{ti}\le\eta$, the log potential increases by at least $(1-\eta)v\cdot b_t-m_t$. After summing, the initial potential costs at most $N\eta$ and the fixed competitor costs at most another $N\eta$. The lower tail below $P_{\max}-6\eta$ and upper tail above $P_{\max}+2\eta$ each force a centered deviation exceeding $N\eta$. Conditional centering kills cross terms, so each second moment is at most $N$. The unit bound applies to the scores being centered, without assuming individual gains are at most one. These are the estimates of [online_step](../../Statement/OnlineStep.lean#L24) and [online](../../Statement/OnlineOptimizer.lean#L10).

Uniform error passes to the two suprema since $A'>0$. In the closed interval of (16), the total tolerance is $(6\cdot2+10)\eta A$. The deduction $44\eta A'$ covers this, and the lower endpoint loses at most $(22+44\cdot2)\eta A\le r/(4M)$. The proof uses the given experiment as its witness here. The exported [Approved](../../Statement/ScorePrecision.lean#L12) asks only for some witness at matching $n,M,r,B$, consistent with §1. This is a property of an output, with no externally visible success test. In particular a fresh choice of replies depending on the draw history is outside the scope.

The witnessing pair gives $A\ge a_{ij}^n$ because the product of letter minima is below the minimum of the products. The level budget follows from $(1+1/J)^J\ge2$ and $\beta^n\ge1-n/J$. The two bit counts give $2^u\ge QM^{n+2}2^{bn}$ and $2^s\ge6nC2^u$. Thus both additive tolerances are at most $\eta A$. The two summands of $N$ separately cover the initial potential and the requested failure bound. This includes $b=0$, $n=1$ and the vacuous confidence request $K=1$. The zero case must be separated before perturbation, since correction may manufacture overlap. The §8 implications follow by applying [Transfer.interval](../../Statement/Transfer.lean#L15) to both $B$ and $y$ and [Transfer.finite](../../Statement/Transfer.lean#L38) to $y$. Nothing in the per-cell probability alone controls a whole path.

### Arithmetic and flags

At $H=0$ all raw gains vanish by convention. At $H>0$ with $x=0$ the normal is zero, and the powered comparison with the sign condition reduces exactly to $c\ge0$. Otherwise taking the $p$th power is reversible after checking signs. The ordered-pair mass contributes the factor two. The smoothed coordinates have common denominator $MQD_0E_0$, which cancels from the powered test. For every trial, $k<2MQ^2$ and hence $B_k\le V^7$. The left product is bounded by $V^{3p+4p(p-1)}$, the right by $V^{3p+(4p+1)(p-1)}$, both within $V^{4p^2}$. The support cap $MQ$ makes the accepted thresholds an initial interval ending at the correct tick. Pulling the rounded coordinates preserves the error bound. The normalized update at the integer multipliers is exactly (15). Starting from all ones, $d_t\le M^2Q^2K_0^t\le K_0^{t+1}$. Summing the exponents gives $N(N+1)/2\le N^2$ for $N>0$. The mean needs the extra factor $N$ in the denominator. No bit bound here covers arbitrary real oracle replies.

For the rational primitive, the strict upper prefix at a nonnegative integer threshold selects exactly one bin. Flat prefixes select none of their zero increments. The midpoint invariant remains valid with non-power-of-two lengths. Counting tapes by first accepted block yields the recurrence for $m_r$ and omission probability $(1-T_0/2^j)^{R_0}$. With $T_0=1$, $j=0$ there is one tape, accepted iff $R_0>0$. For the adaptive argument each node loses at most $\rho$ plus the ideal average of child losses. Conditioning the entire run can change branch probabilities. For example, let a fair root choose immediate success or a child with total three using one two-bit attempt. The latter branch then has successful mass $3/8$ and conditional probability $3/7$, different from its ideal $1/2$. The manuscript avoids this conditioning.

### Corrections checked

* §2 makes explicit that diagonal terms vanish and the true diagonal function can be supplied formally without a query.
* At (20), “exact gain” previously conflicted with the definition of $g$ above (14). For instance with $M=2,Q=1,z=(1,1)$, each raw coefficient is $1-2^{-3/4}$, while both ticks vanish. The revision says that (20) represents the rounded gain exactly.
* §7 now states that the threshold is an integer and the tree finitely branching, with successful masses defined locally before renormalization. These coincide with [lookup_spec](../../Statement/RandomLookup.lean#L88) and [Tree](../../Statement/RandomTree.lean#L54).
* The Lemma 3 reference now gives the full namespace `Prefix.Proposal.evaluate_error`. I checked the remaining declaration locations and the cited joint propositions. All five changes address presentation or precision of scope. The mathematical estimates are unchanged.

## Tightness and cost

Fix the array before choosing $\gamma>0$. Write $m_E=\lceil e^{n\gamma}\rceil$ and $m_L=\lceil n\gamma\rceil$, with $m_L<2$ omitted. For the finite row assume a good outcome, and for each asymptotic row assume eventual approval on the indicated path.

| Test | Full mixture | W11 |
| --- | --- | --- |
| Finite | $1-\sqrt{1-r}\le B\le r$ | Same with $y$ in place of $B$, so $1-\sqrt{1-B}\le y\le 1-(1-B)^2$. The two one-sided sample conditions in §8 have different thresholds. |
| Error exponent | Both limits agree with the corresponding lower and upper limits for $r$ on E and L. | Same on E and L, including shared exact zeros since $r/2\le y\le r$. |
| Success exponent | On E a factor of two can be lost. On L both limits vanish. | Lower and upper limits agree separately on E and vanish on L by $1-r\le 1-y\le3(1-r)$. |
| Rates | Both endpoint sets match those of $r$ on E and L with all boundary memberships. | Same separately on E and L if the eventual hypothesis holds for every path. |

For $x\in\{E,L\}$ use (2) with $M=m_x$, $b=b_x$ and $K=K_x$. The displayed sizes are for a positive-scale cell.

| Item | General | Exponential | Linear |
| --- | --- | --- | --- |
| Full law indices | $M^2(d+2)^{nM}$ | $m_E^2(d_E+2)^{nm_E}$ | $m_L^2(d_L+2)^{nm_L}$ |
| Prefix tolerance | $2^{-s}$ | $2^{-s_E}$ | $2^{-s_L}$ |
| Padded states per pair | $(n+1)(nd+1)^2$ | $(n+1)(nd_E+1)^2$ | $(n+1)(nd_L+1)^2$ |
| Simplex variables and constraints | $M,M+1$ | $m_E,m_E+1$ | $m_L,m_L+1$ |
| Independent ideal draws | $440^3M^{11}+2K\,440^2M^6$ | $440^3m_E^{11}+2K_E\,440^2m_E^6$ | $440^3m_L^{11}+2K_L\,440^2m_L^6$ |

The order shortcut uses two prefix evaluations per grouped mass and one more per internal cumulative value once its endpoints are known. It requires a joint predicate of all densities on one observation. Pairwise overlaps by themselves do not specify that predicate. The horizon's first term grows exponentially on E and polynomially on L. Neither the scale nor the confidence is bounded by the growth law. Formula size for the finite sampler grows with $n$ even at fixed $M$. There is no total runtime, storage or integral implementation claim in W11, and no impossibility result. See [W4](../manuscripts/fourier.md) for the analytical formula and [W12](W12_tapepaper_01.md) for composition with actual integer rows and simultaneous probability.

## Primary comparisons

I checked the following primary texts directly. The manuscript makes no numerical or priority claim.

* [Kontorovich, Lemma 2.2 and Corollary 4.1, equation (4.15)](https://www.cs.bgu.ac.il/~karyeh/mark-conc2.pdf#page=20) give the finite-product total variation estimate. Its union bound recovers the repeated-law loss in (8) after converting between total variation and the sum of absolute differences. The shift (7) requires its own argument.
* [Bhattacharyya et al., Theorem 5 and Definition 7](https://arxiv.org/pdf/2502.10527#page=4) treat similarity of two component-specified product distributions using binned ratios. W11 requires the complete decoded vector for a varying weight and a joint one-observation oracle. A pair similarity approximation alone supplies neither.
* [Heng, Jacob and Ju, Appendix A, equations (8)–(11)](https://arxiv.org/pdf/2012.03103#page=9) give the scalar Bernoulli fixed-sum recurrence. More generally [Del Moral, Doucet and Singh, Lemma 4.1, equations (4.2)–(4.4)](https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_singh_backwardfeynmankac.pdf#page=13) give a backward decomposition. For positive grouped total, normalize the retained increments. Their common factor cancels in the backward kernel, giving precisely the predecessor ratio. Reweighting the final state leaves that kernel unchanged. W11 also handles zero totals, restores letters and pools differently corrected pair orientations.
* [Cesa-Bianchi, Mansour and Stoltz, Lemma 2 and equations (6)–(7)](https://arxiv.org/pdf/math/0602629#page=8) give the product update comparison. With rate $\alpha$ and nonnegative payoffs, $\alpha b_i^2\le\eta b_i$ absorbs the quadratic penalty. The supporting gain, smoothing and two centered tail estimates still need verification.
* [Saad et al., §4, Algorithm 3, lines 1–5](https://arxiv.org/pdf/2003.03830#page=5) give dyadic rejection followed by strict upper cumulative lookup. The finite cap, tape multiplicities and adaptive unnormalized error estimate follow by counting and induction here.

## Independent diagnostics

The following two blocks ran with `python3 -B` under Python 3.14.10, each with exit 0. They are exact regression checks and do not replace a proof.

The first compares each direct unnormalized word mass against separate forward tables and backward simulation. It includes all six orientations for three labels, discarded codes, equality at thresholds, flat prefixes, replies outside the unit interval and positive mass on impossible letters. The rows are densities under the uniform seven-point reference. The output `34992 12 4` counts words tested, zero pair totals and parameter combinations with opposite totals unequal.

```python
from fractions import Fraction as F
from itertools import product, permutations, accumulate
from collections import Counter
from math import prod
rows = sorted(set(permutations([3,0,0])) | set(permutations([F(3,2),F(3,2),0]))) + [(1,1,1)]
cases = empty = asymmetric = 0
for beta,eps in product([F(0),F(1,3),F(1,2),F(1)],[F(0),F(1,32768)]):
    levels = [0,3,3*beta]
    totals = {}
    for i,j,h in permutations(range(3)):
        letters = list(product(range(3), repeat=3))
        q = Counter(tuple(next((k for k in (1,2) if levels[k]<=r[t]),0) for t in (i,j,h)) for r in rows)
        f = list(accumulate([F(q[x],7) for x in letters],initial=F(0)))
        e = [(y+eps*(2*t+(0 if t in (0,27) else (-1)**(i+t))))/(1+54*eps)
             for t,y in enumerate(f)]
        v = [b-a for a,b in zip(e,e[1:])]
        assert min(v)>=0 and sum(v)==1
        assert sum(abs(v[a]*v[b]-F(q[x]*q[y],49)) for a,x in enumerate(letters)
                   for b,y in enumerate(letters))<=12*27*eps
        groups = {(a-1,b-1):range(9*a+3*b,9*a+3*b+3) for a,b in product((1,2),repeat=2)}
        m = {k:e[r.stop]-e[r.start] for k,r in groups.items()}
        D = [Counter({(0,0):F(1)})]
        for t in (1,2):
            u = Counter()
            for (a,b),w in D[-1].items():
                for (c,d),p in m.items():
                    u[a+c,b+d] += w*p
            D.append(u)
        def walk(t,s,p,path):
            if t==0:
                yield path,p
                return
            for k,r in groups.items():
                z = (s[0]-k[0],s[1]-k[1])
                transition = m[k]*D[t-1][z]/D[t][s]
                if transition:
                    for a in r:
                        yield from walk(t-1,z,p*transition*v[a]/m[k],path+(a,))
        recovered = Counter()
        for s,w in D[2].items():
            if w:
                recovered.update(dict(walk(2,s,w*9*beta**max(s),())))
        direct = {(a,b):v[a]*v[b]*min(levels[letters[a][t]]*levels[letters[b][t]]
                                         for t in (0,1)) for a,b in product(range(27),repeat=2)}
        assert recovered==Counter(direct)
        totals[i,j] = sum(recovered.values())
        empty += totals[i,j]==0
        cases += len(direct)
    asymmetric += totals[0,1]!=totals[1,0]
print(cases,empty,asymmetric)
```

The second brackets each nontrivial ratio $X_i/S_X^{1/p}$ between consecutive dyadics. Both endpoints certify the same tick by monotonicity. It compares a normalized rational path with the unreduced integers and independently enumerates small tapes using a library prefix search. Output `360 7434 1359` counts steps, trials and tapes.

```python
from fractions import Fraction as F
from itertools import product, combinations, accumulate
from collections import Counter
from bisect import bisect_right
trials = steps = 0
for M,Q in product((1,2,3,4),(1,4,7)):
    p = M+2
    a = [1]*M
    w = [F(1,M)]*M
    U,V,total = 0,1,F(0)
    rows = list(product((0,1,17), repeat=M))
    for t,b in enumerate(rows):
        D = sum(a)
        X = [(M*(Q-1)*x+D)*y for x,y in zip(a,b)]
        S = sum(x**p for x in X)
        Y = 2*sum(min(x,y) for x,y in combinations(b,2))
        ticks = []
        for i,z in enumerate(b):
            A = 2*Q*z
            k = 0
            for digit in reversed(range((M*Q*Q).bit_length())):
                probe = k+2**digit
                B = probe*Y
                if Y and A>=B and A**p*X[i]**(p*(p-1)) <= (A-B)**p*S**(p-1):
                    k = probe
                trials += 1
            if z and Y:
                unit = 2**56
                lo,hi = 0,unit
                while hi-lo>1:
                    m = (hi+lo)//2
                    if m**p*S <= X[i]**p*unit**p:
                        lo = m
                    else:
                        hi = m
                for root in (lo,hi):
                    assert k == (F(A,Y)*(1-F(root,unit)**(p-1)))//1
            else:
                assert k==0
            ticks.append(k)
        C = [M*(Q-1)*k + sum(ticks) for k in ticks]
        g = [F(Q-1,Q)*F(k,Q)+F(sum(ticks),M*Q*Q) for k in ticks]
        cost = sum(x*y for x,y in zip(w,g))
        total += cost
        w = [x*(1+y/(M*Q*Q))/(1+cost/(M*Q*Q)) for x,y in zip(w,g)]
        d = D*M*Q**2
        U,V = U*d+V*sum(x*y for x,y in zip(a,C)),V*d
        a = [x*(M*M*Q**4+y) for x,y in zip(a,C)]
        assert w==[F(x,sum(a)) for x in a] and F(U,(t+1)*V)==total/(t+1)
        steps += 1
tapes = 0
for weights in ((0,1,0),(1,0,4,0,1),(0,2,1,0),(1,2,0,1)):
    T = sum(weights)
    prefix = list(accumulate(weights))
    for j,R in product(range((T-1).bit_length(),(2*T).bit_length()),range(4)):
        base = 2**j
        result = Counter()
        for tape in product(range(base),repeat=R):
            i = next((bisect_right(prefix,x) for x in tape if x<T),None)
            result[i] += 1
            tapes += 1
        assert result[None]==(base-T)**R
        assert all(result[i]*T==w*(base**R-result[None]) for i,w in enumerate(weights))
print(steps,trials,tapes)
```

## Formal verification and outcome

I inspected the exact types and existing logs. The [environment](../ENVIRONMENT.md) uses Lean 4.37.0-rc1 and its bundled Lean4Lean. Each listed command is `bash scripts/verify.sh theorem Statement.X MinimaxTesting.Y` with X and Y as below. The logs report only `propext`, `Classical.choice` and `Quot.sound`, both kernels accepting and exit 0. I ran no Lean jobs. The coordinator owns independent repetitions.

| Claims and exact type | Revision | X | Y | Recorded replay |
| --- | --- | --- | --- | --- |
| V11-P/C/S/G/R [joint theorem](../../Statement/Computation.lean#L87-L98) | `4639118` | Computation | computation | [54,626 declarations](../logs/computation-4639118.log) |
| V11-P/S [streaming](../../Statement/Streaming.lean#L15) | `e6d5475` | Streaming | streaming | [53,559 declarations](../logs/streaming-e6d5475.log) |
| V11-S/T [synthesis](../../Statement/Synthesis.lean#L17) | `01d1a31` | Synthesis | FourierTests.synthesis | [53,521 declarations](../logs/synthesis-01d1a31.log) |
| V11-T [recovery](../../Statement/GapRecovery.lean#L84) | `722fa9d` | GapRecovery | Gap.recovery | [34,401 declarations](../logs/gap-722fa9d.log) |

**Accepted at `f7e021a` for the stated scope.** No open mathematical objection to [the preprint](../manuscripts/sampling.md). This verdict covers the single-cell ideal-draw theorem, its conditional implications and the separate rational primitive. The [board](../BOARD.md#research-avenues) tracks further execution, cost and simultaneous confidence work and the coordinator's clean repetition.
