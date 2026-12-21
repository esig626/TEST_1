# A3 independent review of cost, probability and the mixture gap

[Shared board](../BOARD.md) · [Research brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A3_cost_01, A3 |
| Agent and date claimed | cost_review, 2026-12-21 |
| Starting revision | `32e9132` |
| Exact question and method | Independently reconstruct and challenge the T2 algorithm and error model at `790ef46`, A2-G/R at `f382cda` I3 and the added [R1](R1_coord_02.md) scope review at `dbf0692`. Compare with primary literature and reproduce numerical evidence if applicable. |
| Dependencies and their verification status | [T2](T2_coord_01.md), [A2](A2_refcheck_01.md) and [I3](I3_formal_02.md) pending review. Coordinator runs Lean checking, axiom audit and independent kernel replay. |

## Claims and verdicts

All mathematical statements in this review are **sketches**. The review distinguishes mathematical scope, source inspection and kernel checks. Only the coordinator runs the verification suite. All experiments, arrays and single-observation integrals here use the [frozen problem](../../Statement.lean). The family is fixed on every admissible $(n,M)$ before either rate path is chosen.

| Claim reviewed | Scope | Assessment |
| --- | --- | --- |
| T2-P at `790ef46` | Every legal row, any measurable laws, weights on the entire simplex | Valid change of measure, including zero density regions. |
| T2-Q at `790ef46` | Deterministic dyadic enclosures for one-letter overlaps and joint likelihood-ratio prefix probabilities. A positive scale, zero flag or corresponding promise is required for a total algorithm. | No obstruction to the uniform error estimates. Specify the encoding of empty cells below. |
| T2-R at `790ef46` | Conditional on that interface, high probability per row, polynomial work outside the oracle in $n,M,b$ and the confidence bit count | The large polynomial estimate survives the implementation details below. The smaller displayed sampling count needs the cost of capped trials if these are charged. No certificate for a particular random output. |
| A2-G/R at `f382cda` | A2-G concerns two optimized scalars alone even over the entire grid. A2-R allows all common auxiliary probabilities. | Both arguments hold under the stated quantifiers. Recovery uses a product calculation. The binary refinement and all-auxiliary equality have no declarations in the reviewed I3 sources. |
| I3 at `715456a`, `9c4efa8` and `50eb0d3` | Every $n\ge1,M\ge2$ admits two experiments on $\mathbb N$ with matched optimized mixture value and the asserted success bounds | Source and mathematical claims agree for the finite witnesses and for the simultaneous rate limits in `sharp_gap`. |
| R1 at `dbf0692` | One array for all paths in any injectively enumerated sequence of regime and positive rate pairs, with arbitrary unit-interval target sequences | Source and claim agree. The eventual start may depend on the path. |

## Attempt history

| Date | Review | Challenge and outcome |
| --- | --- | --- |
| 2026-12-21 | Claimed at `930ee18` from `32e9132`. Read T2 and derived its probability and cost bounds independently. | Tested non-domination, vanishing overlap, empty bins, conditioning on tiny cells, approximate derivatives, denominators and adaptive rejection. See the implementation qualifications below. |
| 2026-12-21 | A2-G/R and I3 | Reconstructed both arrays, including incomplete groups and zero weights. Inspected finite source and repeated the arithmetic checks using independent code. |
| 2026-12-21 | Coordinator added R1 | Tested dense path collections and repeated collisions. A least-index rule avoids the need for simultaneous separation of infinitely many paths. |

## Independent probability and cost audit

Write $P_i=R_i^{\otimes n}$, $a_i=dP_i/d\mu^{\otimes n}$ for the product of the individual densities relative to the uniform average $\mu$, $r=e_n^\star$, $S=1-r$, $T$ for the integrated power converse at $p=M+2$ and $K=\binom M2$. Use $G_w,H,h_w,A,\eta,J,U,V,D,P,C,L,\beta$ as in [T2](T2_coord_01.md). The product expressions here justify the algorithm.

### A3-P · Change of measure

For nonnegative vectors, an increase $v$ in the weighted vector increases its norm by at most $\|v\|_p\le\sum v_i$. Thus $G$ is monotone in each input and in each weight. Retaining a coordinate of largest **unweighted** $z_i$ in the norm leaves $G_w\le\sum_{j\ne i} z_j\le H$. In particular $G_w=0$ when $H=0$. The same domination holds on replacing the norm by a maximum. The dual formula therefore gives $r\le A$, while equal weights on a single pair give $r\ge\int\min(a_i,a_j)/2$, hence $A\le2Kr$. The maximum of the integrated $G$ over weights is attained since its change under a weight perturbation is at most twice the weight 1-distance after integration.

Expand $G_w=Hh_w$. Each pair minimum vanishes outside $\{a_i>0\}$. On this set change to $P_i$, giving the pair contribution $\mathbb E_{P_i}\min(1,Z_j)h_w(Z)$ because $h_w$ has degree zero. The $i$th coordinate is one almost surely. The expectation under $R_i$ of any letter ratio $f_k/f_i$ is **at most** one, including when $R_k$ has a component singular to $R_i$. This is all the tail proof needs.

### A3-Q · Tails, quantization and approximation of a cumulative distribution

The largest one-letter overlap $d$ satisfies $d^n\le A\le Kd$. For the lower bound multiply letter minima, and for the upper bound marginalize each product overlap to one letter. If $d=0$, $r=T=0$. Otherwise enclosure widths $2^{-t}$ with $t=1,2,\ldots$ yield a positive lower estimate above the current width once $2^{-t}<d/2$. At stopping, the estimate is at least $d/2$, so rounding down to a power of two loses at most another factor two. A test waiting only for this event fails to terminate at $d=0$.

For each pair the mass removed on $f_j/f_i<2^{-U}$ at a specified letter is at most $2^{-U}$ by bounding the weight by $Z_j$ and integrating out the other letters. Each upper tail costs at most $2^{-U}$ by Markov. Union bounds cost at most $\eta L$ overall. Zeroing the tiny nonpair entries changes each aggregated ratio by at most $\Delta=2^{(n-1)U-V}$. Before and after this operation $H\ge2^{-nU}$. Since $|\delta G|\le2\Delta$, $|\delta H|\le K\Delta$ and $G\le H$, the quotient changes by at most $(K+2)2^{nU}\Delta\le\eta$. Rounding down preserves each nonzero aggregate within a factor $\beta^n\le e^{\eta/4}\le1+\eta$. This bounds the score error by another $\eta$ and the mass error by $\eta$ times the original mass. There is no division by an approximate probability at this stage.

**Encoding qualification.** Give every non-discard slot a valid interpretation, even when the true slot probability is zero. The clamped approximations can assign positive mass to an impossible tuple. Omit coordinate $i$ and set it to one implicitly. Encode $j$ first as one of $2D+1$ exponents, then each of the remaining $M-2$ coordinates as zero or one of the exponents. Pad the $(2D+1)(2D+2)^{M-2}$ tuples plus a discard slot up to a power of two. Only the suffix after the tuples is discard. Assign the true discard mass to its first slot. This stays within $C$ and makes each $j$ block contiguous. The predicates compare exact ratios to dyadic cutoffs and to powers of $\beta$, with bins closed at the bottom and open at the top inside the retained range. The oracle must handle atoms on boundaries.

For a prefix midpoint the rounded estimate and both bounding parent estimates are within $2\cdot2^{-P}$ of their true counterparts. Monotonicity implies the same after clamping, even if a parent has zero estimated mass. Differences give nonnegative slot masses with total absolute error at most $4C2^{-P}$. The deterministic tree convention makes repeated requests agree. Telescoping the $n$ tensor factors against a test in $[0,1]$ gives aggregate discrepancy at most $4KnC2^{-P}\le\eta L$ after summing pairs. Thus $|A'-A|\le3\eta A$. For the unnormalized objective the preceding estimates total at most $5\eta A$, within the stated $10\eta A$. This estimate holds simultaneously at every weight.

### A3-R · Sampling, concentration and optimization

Let $p_\ell$ be a non-discard marginal mass for a given pair and $c_t(s)$ the mass after $t$ letters at exponent sum $s$, with $c_0(0)=1$. Sample a pair and terminal sum proportionally to $c_n(s)\min(1,\beta^s)$. The backward probabilities $p_\ell c_{t-1}(s-\ell)/c_t(s)$ telescope to the product of letter probabilities divided by the terminal mass. For each selected $\ell$, draw a single uniform integer in the dyadic cumulative interval of its block and use binary search for its slot. This completes the joint draw. Every sampled denominator is positive. Direct approximation of tiny conditional probabilities could be unstable, but these draws use exact integer arithmetic for the approximate law.

Compare to ideal draws with unlimited independent fair bits. Each integer draw from a range of size $d'>1$ uses $\lceil\log_2 d'\rceil$ bits per trial and accepts integers below $d'$. Singletons cost no bits. With at most $N(2n+2)$ draws, a union bound conditional on the previous draws gives cap failure at most $\alpha/2$ with the stated cap. Analyze concentration on the ideal sequence and couple the two algorithms until the first cap failure. Conditioning on no failure could bias the sequence.

On the simplex with $w_i\ge\eta/M$, the score gradient is nonnegative and $\sum w_i\partial_i h=h\le1$ by homogeneity in $w$. Its 1-norm and Euclidean norm are bounded by $M/\eta$. The zero case is constant. Thus both expected and empirical scores vary by at most $\eta/2$ inside each grid cube. Take representatives **inside the restricted simplex**. Two-sided Hoeffding and a union bound over at most $(2+4M/\eta^2)^M$ representatives yield uniform discrepancy $\le2\eta$ except with probability $\alpha/2$.

Mixing an optimizer with the uniform law costs at most $\eta$ in normalized expectation. For the empirical objective $F$, a step $x^+=\Pi(x+\rho g)$ with gradient error at most $\eta/4$, $\|g\|_2\le B$ and comparator $y$ in the restricted simplex gives

$$F(y)-F(x)\le\frac{\|x-y\|_2^2-\|x^+-y\|_2^2}{2\rho}+\rho B^2/2+\eta/2.$$

This follows from concavity, projection and diameter at most two. With $\rho=1/(Bm)$ and $m^2$ steps, averaging the pre-step iterates costs at most $5B/(2m)+\eta/2\le9\eta/8$. Even charging $4\eta$ for optimization, $\eta$ for final evaluation and $4\eta$ for two uniform deviations, the total discrepancy is bounded by $10\eta A+10\eta A'\le30\eta A$. Subtracting $40\eta A'$ and clipping gives $T-80\eta A\le\widehat T\le T$. This analysis uses the good event. A single output lacks a deterministic certificate.

### Bit accounting and implementation qualifications

1. Use confidence input $a\ge1$ an integer with $\alpha=2^{-a}$. For other targets take a stronger dyadic budget. Arbitrary real inputs have no automatic bit representation. In $N$ replace natural logarithms by upper bounds from ceiling binary logarithms, computable by integer comparisons. All remaining cutoffs are dyadic or rational powers. Specify deterministic oracle answers in $O(P+1)$ bits at precision $P$ or charge conversion to this format to the oracle. Computing exact joint ratio predicates under the one-letter laws is a substantive access requirement.
2. The marginal convolution uses denominators $2^{tP}$. Terminal weights share denominator $2^{nP}(J+1)^{nD}$ since only **negative** powers of $\beta$ contribute a multiplier different from one. Use integer numerators directly for sampling. For cap $c$ allow $O(Nnc)$ trial operations in addition to the table scans in T2, with up to $O(W+\log(KnD))$ random bits per trial. Arithmetic to decode a prefix into lexicographic digits is polynomial even if one charges $O(M)$ divisions per prefix. Prefix **queries** need no extra factor for rejection because each conditional draw searches after acceptance.
3. For aggregated nonzero $z_i$ use common denominator $(J(J+1))^{nD}$. Each such coordinate and $H$ on valid tuples lie between $2^{-O(W)}$ and $2^{O(W)}$. The norm $v$ is at least $\eta/M$ since $z_i=1$ for the omitted coordinate. Enclose $v$ by rational bisection using $v^p=\sum(w_jz_j)^p$. On $v\ge\eta/(2M)$ the absolute derivative in $v$ of the gradient coordinate is
   $$(p-1)z_j(w_jz_j)^{p-1}/(H v^p)\le2^{O(p(W+\log(M/\eta)))}.$$
   This also covers cancellation when one coordinate dominates. Enclose each component to $\eta/(16M)$ and round on a fixed grid of at most that spacing, then average. The Euclidean gradient error stays below $\eta/4$. Round individual final scores before averaging to prevent denominator growth.
4. For projection start from uniform weights with common denominator divisible by the floor denominator and the fixed step times gradient denominator. Sorting the shifted vector, subtracting the common threshold on active coordinates and clipping adds a factor at most $M$ per step to this common denominator. Maintain nested multiples, so the average adds only a factor $m^2$. Bit length is $O(m^2\log M+\log(NBmM/\eta))$ using the fixed grid above. With T2's $Z$, $W=O(Z^3)$, $O(Z^4)$ bisections suffice per norm and common powers can be compared using $O(Z^6)$ bits. Even $m^2 NM$ scalar evaluations times $O(Z^4)$ steps times $O(Mp)$ multiplications per step fit $O(Z^{12})$ operations. Tables, prefix work and capped trials also fit. The loose $O(Z^{24})$ schoolbook bit work and $O(Z^{12})$ working bits are credible with these conventions.

| Cost outside oracle | General | Exponential path | Linear path |
| --- | --- | --- | --- |
| Integral calls | $O(K(b+1)+KDH_0+NnH_0^2)$ with $H_0=\lceil\log_2 C\rceil$ | $\exp(O(n\gamma))\operatorname{poly}(n,b,a)$ | $\operatorname{poly}_\gamma(n,b,a)$ |
| Optimization | $M$ weights, one equality and $M$ floors, $m^2$ updates | $\Theta(e^{n\gamma})$ weights | $\Theta_\gamma(n)$ weights |
| Tables, work and precision | $O(Kn^2D)$ entries, above work and memory bounds, $P$ prefix bits | Each bounded by $\exp(O(n\gamma))\operatorname{poly}(n,b,a)$ | Each polynomial in $n,b,a$ for fixed $\gamma$ |

Both scalings leave $b$ unrestricted. Neither fixed absolute accuracy nor a uniform bound in $n,M$ on the total cost follows. The tables grow with $n$ even for fixed $M$, so this evaluation alone does not supply the analytical size target.

## Independent mathematical review

### A2-G and I3

Set $d=\lceil\sqrt M\rceil$. Partition labels by the integer quotient of their zero-based index by $d$. There are at most $d$ nonempty groups, each of size $m_g\le d$, with a full first group. In A use one-letter blank probability $(1-1/d)^{1/n}$ and otherwise disclose the group. In D always disclose it. Different positive reports cannot occur jointly under any label. The probability of disclosure for the whole sample is $q=1/d$ in A and $q=1$ in D.

For either array, a joint rule reaching success $s$ requires $\sum_g(m_gs-q)_+\le1-q$. Indeed, the total success in group $g$ is at most $q$ plus the blank mass allocated to that group. Conversely allocate the blank mass to meet the positive deficits and split each group's share uniformly among its labels, also splitting uniformly upon disclosure. Any remaining mass or impossible sample can go to a fixed label. This works even at $q=1$ when the deficits must vanish. Hence D has success $1/d$. In A uniform guessing gives at least $1/M$, and summing over groups gives at most $(1-q+\lceil M/d\rceil q)/M\le2/M$. The Lean bound charges the entire unit mass at the blank and allows unused groups, which still gives $2/M$.

At target success $1/d$ take separate tests equal to $1/(dq)$ upon disclosure of the specified group and zero elsewhere. Under any common mixture with group weights $W_g$, total test cost is $\sum_gm_gW_g/d\le1$. This bounds the optimized binary sum and therefore the Rényi sum, including absent groups and infinite divergences. For the reverse constraint concentrate the mixture on one label of the first group. For these $d$ labels the two laws coincide, and the summed forward terms are at least $d s^p$ for every conjugate $p>1$. All other summands are nonnegative. Sending $p$ down to one gives $s\le1/d$. Thus both optimized scalars equal $1-1/d$ on both arrays. The simultaneous tests need not sum to one, which explains why A can have lower true success.

**A3-I at `50eb0d3`.** The `sharp_gap` theorem chooses both arrays before quantifying over $\gamma$. The total functions assign zero to invalid rows, eventually absent from each path. Every success used inside a real logarithm is eventually positive. For A the true exponent lies between $(\log M-\log 2)/n$ and $\log M/n$. The other three exponents equal $\log d/n$, within $\log 2/n$ of $\log M/(2n)$. Hence at every exponential rate the exponents converge to $\gamma,\gamma/2,\gamma/2,\gamma/2$ in the order of `limits`. All four vanish under linear growth. The matching of entire scalar tables excludes every method using those scalars alone for universal success exponent recovery. The formal theorem refers to the frozen scalar. The extra binary scalar is covered by the sketch above. No lower bound on methods reading the laws follows.

### A2-R

For a common probability $Q$ define $c_i=\sup\{t\ge0:Q\ge tP_i\}$. Domination holds at the supremum by taking limits on each measurable set. For any rule with minimum success $s$, $s\sum c_i\le\sum QK_i=1$. Taking the supremum over rules gives $\sum c_i\le1/S$. Least-favourable weights $w$ in the frozen dual give equality for the probability with density $\max_i w_i a_i/S$, since $c_i\ge w_i/S$. This requires $S>0$, guaranteed by uniform guessing.

At this auxiliary each binary cost is at least $s c_i$. For $c_i>0$, $P_i\ll Q$ and its density is bounded by $1/c_i$. Every forward moment at order $\lambda>1$ is at most $c_i^{1-\lambda}$. The forward supremum thus also reaches at least $s c_i$ by $\lambda\to\infty$. Zero coefficients require only nonnegativity. The summed constraint forces $s\le S$. Conversely any rule witnesses both constraints at any positive tolerance covering its risk, for every $Q$. Taking infima handles zero risk and possible nonattainment. This recovery requires the weighted product maximum and its normalization.

### R1

The least-index construction in `prescribe` uses injectivity of the **pair** of regime and rate. Same-regime arguments differing by at least one before taking ceilings give distinct cells. For positive rates $a<c$, $n(c-a)\ge1$ eventually suffices in both regimes. For distinct regimes $e^{nc}\ge(1+nc/2)^2>na+1$ eventually. Thus for each fixed $i$ the finitely many earlier paths eventually miss its cell, even if infinitely many later paths keep intersecting. On valid cells `exact_range` realizes $u_i(n)(1-1/M)$ for the least matching index. Since $M\to\infty$, the discrepancy is bounded by $1/M$ and every real limit is preserved in both directions. The array and all assigned sequences are fixed before the individual eventual statements.

This even permits disjoint dense sets of prescribed reliable and strong rates in each regime, by interleaving two disjoint countable dense subsets with targets zero and one. Every positive rate would then be a boundary of both sets. The theorem gives neither arbitrary uncountable assignments nor a uniform onset in $i$. It is an existence statement with no computational procedure for the least-index search over an arbitrary infinite input.

## Four tests

Let $B_0$ denote the frozen bound. For T2 the comparisons below require the good event and the T1 margin. Indeed $80\eta A\le r/(4M)\le r\sqrt S/4$. Simultaneous use across the countable grid can allocate failure budgets proportional to $1/(n^2M^2)$. For a fixed array this covers every path on the same high-probability event.

| Test | Frozen mixture | T2 output |
| --- | --- | --- |
| Every legal row | $1-\sqrt S\le B_0\le r$ | Same bounds, hence $1-\sqrt{1-B_0}\le\widehat T\le1-(1-B_0)^2$ |
| Error | Both laws preserve both limits with simultaneous zeros by $r/2\le B_0\le r$ | Identical conclusion |
| Success | Both limits vanish for linear growth. In exponential growth the half-factor loss for either limit is attained by A. | $S\le1-\widehat T\le(9/4)S$ preserves both limits under both laws. |
| Rates | In both laws the reliable and strong sets equal the true sets, including boundaries | Same on the joint good event |

## Independent arithmetic replication

A2's partial-group check was the sole numerical evidence in the assigned sketches. This independent Python 3 code, run from the repository root at `9c4efa8`, printed `63 343` and exited 0. It counts label quotients directly and tests the group vertices. No numerical check proves the general assertion.

```python
from collections import Counter
from fractions import Fraction
checks, corners = 0, 0
for M in range(2, 65):
    k = next(z for z in range(2, M+1) if z*z >= M)
    groups = Counter(i//k for i in range(M))
    assert groups[0] == max(groups.values()) == k
    assert len(groups) <= k
    assert sum(groups.values()) == M
    budget = Fraction(k-1, k) + sum(Fraction(1,k) for g in groups)
    assert 1 <= budget <= 2
    for g in groups:
        cost = sum(Fraction((i//k == g),k) for i in range(M))
        assert cost <= 1
        assert k*cost == groups[g]
        corners += 1
    checks += 1
print(checks, corners)
```

## Primary literature

* [Bhattacharyya et al., Theorem 5, Section 5 and Definition 7](https://arxiv.org/pdf/2502.10527#page=4) give deterministic multiplicative approximation of statistical similarity for a pair of succinctly represented product laws. T2 uses related likelihood-ratio discretization. The joint prefix oracle, many labels and empirical optimization are additional arguments.
* [Hoeffding, Theorem 2, (2.6)](https://www.cs.rpi.edu/academics/courses/spring06/random/hoefding.pdf#page=5) gives the fixed-representative upper tail. Applying it to the complement gives the other tail. [Zinkevich, proof of Theorem 1 in Section 2.1](https://www.cs.cmu.edu/~maz/publications/techconvex.pdf#page=4) gives the projection inequality. The constant step and gradient perturbation are treated above.
* [Polyanskiy and Verdú, proof of Theorem 1, (34)–(35)](https://arxiv.org/pdf/1309.0141#page=5) use the common-auxiliary sum of binary costs. [Vazquez-Vilar et al., Theorem 1, (13)–(15)](https://arxiv.org/pdf/1411.3292#page=4) identify the normalized weighted maximum in a Bayesian joint binary test. A2-R combines that choice with minimax weights and a per-label forward bound. These sources alone do not compare the two matched scalar tables or prescribe growth paths. No priority claim is made.

## Formal scope and replication

I read the source with `git show REV:Statement/FILE.lean`. The linked line ranges give the complete types with their file-level binders at these revisions. The official check uses `bash scripts/verify.sh theorem Statement.FILE MinimaxTesting.NAME` with Lean `4.37.0-rc1` and the [pinned dependencies](../ENVIRONMENT.md). The coordinator runs these commands and records the transitive axiom list, kernel results and exits in the [logs](../logs). Those checks were pending during this source review.

| Revision | FILE | NAME and exact type |
| --- | --- | --- |
| `715456a` | GapGroups | [Gap.low_success](../../Statement/GapGroups.lean#L114-L116) |
| `715456a` | GapTests | [Gap.mixture_lower](../../Statement/GapTests.lean#L94-L98) |
| `715456a` | GapEqual | [Gap.group_upper](../../Statement/GapEqual.lean#L80-L82) |
| `9c4efa8` | Gap | [Gap.high_success](../../Statement/Gap.lean#L53-L55) |
| `9c4efa8` | Gap | [Gap.matched and Matched](../../Statement/Gap.lean#L78-L88) |
| `50eb0d3` | GapRates | [Gap.path_limits and definitions](../../Statement/GapRates.lean#L63-L79) |
| `50eb0d3` | GapRates | [Gap.sharp_gap](../../Statement/GapRates.lean#L125-L132) |
| `dbf0692` | RatePaths | [Realization.prescribe](../../Statement/RatePaths.lean#L67-L76) |

## Outcome

No unresolved mathematical objection to the cited I3 and R1 declarations. T2 requires the explicit interface and bit conventions above, plus formal verification. A2-R and the extension to optimized binary costs require separate declarations. A deterministic evaluator with comparable cost, bounded analytical size and the cost of the arbitrary-measure oracle remain outside this audit. Continue the relevant [research avenues](../BOARD.md#research-avenues).
