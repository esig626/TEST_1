# A25. Independent audit of the simultaneous rate sets

[Board](../BOARD.md#research-avenues) · [Research brief](../BRIEF.md) · [R3](R3_inverse_01.md) · [R4](R4_coord_26.md)

## Assignment and history

| Field | Entry |
| --- | --- |
| Attempt | A25_gridcheck_01, gridcheck, 2026-12-21 |
| Starting revision | `2a7b0ced2bd8af9b8c5f509df784fb29888764049c327c83f81d92a43ab37b1d` |
| Reviewed revision | `c81c698eaee5d2941acabf8dfbf2e80e3dec0e4b0e632a7cc30af03a31f07127` |
| Scope | Check all quantifiers, ceiling conventions, simultaneous realization, convergence and the first conjunct of `MinimaxTesting.classification`. |
| Inputs | [Frozen problem](../../Statement.lean), [W4](../manuscripts/fourier.md), [W7](../manuscripts/boundaries.md), [Realization](../../Statement/Realization.lean), [RatePaths](../../Statement/RatePaths.lean) and [FourierTests](../../Statement/FourierTests.lean). |

I reconstructed the argument from the target before inspecting the four new modules. I then compared their definitions and proofs with the intended mathematical claims, checked that these files matched `c81c698` and ran `sha256sum -c FROZEN.sha256`. All four hashes passed. The independent diagnostics below use exact arithmetic.

## Claims and formal scope

Each row is a **sketch** pending audit of the transitive axioms and the two kernel replays for the new joint declaration. The linked statements give the exact Lean types at the reviewed revision. All R3 and R4 declarations below use prefix `MinimaxTesting.Realization`.

| ID | Exact type and module | Audit result |
| --- | --- | --- |
| A25-I | [GridInverse, grid_inverse](../../Statement/GridInverse.lean#L32-L37) | One family chosen before either path, with eventual equality and equivalence for every real limit. |
| A25-C | [RateIntervals, in_cell](../../Statement/RateIntervals.lean#L15-L16) | Both ceiling grids, positive rates and valid cells. |
| A25-R | [RateIntervals, in_region](../../Statement/RateIntervals.lean#L35-L40) | Arbitrary real table, all real targets, positive rates. |
| A25-F | [RegionFamily, criterion](../../Statement/RegionFamily.lean#L25-L28) | The Fourier score identifies every limit set of every array of legal cells. |
| A25-T | [RegionFamily, of_cells](../../Statement/RegionFamily.lean#L42-L44) | One bounded representative common to both regimes. |
| A25-A | [RegionFamily, attained_iff](../../Statement/RegionFamily.lean#L57-L82) | Equivalence for every joint family of sets. |
| A25-J | [Classification, MinimaxTesting.classification](../../Statement/Classification.lean#L13-L34) | `Regions.{u}` contains the above assertions. The other conjuncts have the [Resolution](../../Statement/Resolution.lean) type and separate audits. |

The pinned [environment](../ENVIRONMENT.md) uses Lean 4.37.0-rc1, bundled Lean4Lean and Mathlib `31ce06ea`. The replication command for the joint claim at `c81c698` is

```bash
bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification
```

I did not launch Lean builds. The coordinator owns the logs, axiom list, kernel results, exit status and clean repeat. I saw no placeholder or added axiom in these four sources.

## Independent derivation and challenges

**A25-C and A25-R.** For $M\ge2$ the ceiling equals $M$ precisely on $(M-1,M]$. Pulling this interval back by $n\gamma$ gives $((M-1)/n,M/n]$, and by $\exp(n\gamma)$ gives $(\log(M-1)/n,\log M/n]$. The lower logarithm is defined even at $M=2$. At every positive $n$ the union of the legal cells is $(0,\infty)$ for exponential growth and $(1/n,\infty)$ for linear growth. In particular $\gamma=1/n$ belongs to no legal linear cell on that row. The strict condition $n>1/\gamma$ eventually holds at each fixed positive rate.

For a table $q$ and target $x$, [region](../../Statement/RateIntervals.lean#L35-L37) is the set

$$
(0,\infty)\cap
\bigcap_{k\ge1}\bigcup_{N\ge1}\bigcap_{n\ge N}
\bigcup_{\substack{M\ge2\\ |q(n,M)-x|\le 1/k}} I_e(n,M).
$$

An interval witness necessarily uses the unique ceiling $m_n$. Given $\varepsilon>0$, choosing an integer $k>1/\varepsilon$ upgrades the weak score inequality to strict error below $\varepsilon$. In reverse, combine convergence at $1/k$ with eventual admissibility. The start may depend on $k$, the target and the path. Exchanging the first two operations would erroneously demand eventual equality for a sequence such as $1/n$ tending to zero. Reversing a half-open interval would select the wrong cell at an integer input, an error that can recur forever at $\gamma=1$ or $\gamma=\log 2$ on the respective grids.

**A25-I.** Fix both tables $u_e(n,M)\in[0,1]$ first. Use the exponential table exactly when $M>n^2$, and denote the selected value by $t$. For a fixed linear rate, $n\ge\gamma$ gives $m_n\le n^2$. For a fixed exponential rate, $\exp(n\gamma)\ge(n\gamma)^3/6>n^2$ for $n>6/\gamma^3$. Both paths thus eventually read their own table, even when the tables disagree everywhere. A uniform onset is impossible in general. For every $n\ge1$ the rates $2/n$ and $\log(2)/n$ meet the same legal cell $M=2$ on their respective grids. Opposite constant tables would force incompatible errors there.

For each legal cell take a blank with probability $q=t^{1/n}$ and reveal $c+1$ otherwise. The all-blank sample has mass $t$ under every label. At that sample the correct probabilities across labels sum to one, so at least one conditional error is at least $1-1/M$. This gives a lower bound $t(1-1/M)$ on worst error. Uniform guessing there and decoding the first reveal elsewhere attains it, including $t=0,1$. A fixed decision on impossible inputs ensures normalization everywhere. This uses no prior or minimax interchange. [reveal_risk](../../Statement/Realization.lean#L75-L112) applies to the actual frozen risk. Since $|t-t(1-1/M)|\le1/M$, each fixed path has exactly the prescribed real limits and nonconvergence. This also checks the division argument in R3 independently.

**A25-F, A25-T, A25-A and A25-J.** [Cell](../../Statement/FourierTests.lean#L38-L42) allows its observation space, dominating probability and laws to vary with $(n,M)$ in any fixed universe. The three values must come from the same experiment at that cell. A dominating probability exists by equal mixing. The [finite comparison](../../Statement/FourierTests.lean#L44-L74) gives $0\le r-t\le 1/(M+2)$ for the risk $r$ and Fourier score $t$. Hence every real limit agrees on either growing grid. This verifies the use of `all_limits` for arbitrary arrays. Cells outside the admissible range can be set to zero to obtain a globally bounded representative. No intermediate limit equivalence with the mixture is needed.

[Represented](../../Statement/RegionFamily.lean#L15-L23) chooses one pair of tables before all $e,x$. [Attained](../../Statement/RegionFamily.lean#L22-L23) chooses one family on $\mathbb N$ for the entire function $D$. For necessity that family's bounded risk itself supplies a table. The separate criterion gives a one-observation representative for any original array. For sufficiency `grid_inverse` supplies one witness and `in_region` transfers every limit in both directions. Each set excludes nonpositive rates. Limits outside $[0,1]$ have empty sets, different limits have disjoint sets within a regime, and rates in none of the sets have no limit. The countable-space witness preserves these sets. It need not duplicate the original finite risks. Choosing a different table for each target would defeat the disjointness test.

## Independent diagnostics

I ran the following with `python3 -B` (3.14.10). For the exponential rows, $\exp(jn\gamma)=a^j$ allows checking exact ties without rounding logarithms. The second test challenges selector equality at $n=4$ on the paths $\gamma=4$ and $\gamma=\log 2$. The last test enumerates every sample. It bounds success from above by the sum of the maximum likelihoods divided by $M$ and independently checks every truth's decoding error. The output was `2322 18 765 36`, respectively valid row tests, invalid rows, valid ties and reveal experiments. Exit status was 0. These checks supply no proof of an infinite assertion.

```python
from fractions import Fraction as Q
from itertools import product
from math import prod

points = invalid = ties = 0
for expo, n, m, d in product((0, 1), range(1, 10), range(1, 23), (-1, 0, 1)):
    a = Q(m) + Q(d, 3)
    if expo and a <= 1:
        continue
    # gamma = log(a)/n or a/n. Also check the row with twice as many draws.
    for j in (1, 2):
        z = a**j if expo else j*a
        if z <= 1:
            invalid += 1
            continue
        M = -(-z.numerator // z.denominator)
        assert [v for v in range(M-1, M+2) if v >= 2 and v-1 < z <= v] == [M]
        assert (M <= m**j if expo else M <= j*m) == (d <= 0)
        points += 1
        ties += int(z == M)
for n in range(1, 41):
    assert (2**n > n*n) == (n == 1 or n >= 5)
    assert (4*n <= n*n) == (n >= 4)
assert 2**4 == 4*4

laws = 0
for n, m, q in product(range(1, 5), range(2, 5), (Q(0), Q(1,3), Q(1))):
    error = [Q(0)]*m
    upper = Q(0)
    for row in product(range(m+1), repeat=n):
        truth = [prod(q if y == 0 else (1-q)*int(y == c) for y in row)
                 for c in range(1, m+1)]
        upper += max(truth)/m
        pick = next((y for y in row if y), 0)
        for c, p in enumerate(truth, 1):
            error[c-1] += p*(1-(int(c == pick) if pick else Q(1,m)))
    assert 1-upper == min(error) == max(error) == q**n*(1-Q(1,m))
    laws += 1
print(points, invalid, ties, laws)
```

## Tightness and cost

These are consequences of [W4](../manuscripts/fourier.md), [W3](../manuscripts/mixture-gap.md) and the R3-X sketch. A25 supplies no new tensorisation or cost lower bound.

| Test | Comparison |
| --- | --- |
| Finite | The full mixture and Fourier score both lie in $[1-\sqrt{1-r},r]$. The reveal formula gives the exact finite risk of the selected table. |
| Error exponents | On each grid both lower and upper limits agree for mixture, score and risk. In R3 the eventual multiplier lies in $[1/2,1]$, which preserves both limits for the table and its exact zeros. |
| Success exponents | Fourier and risk agree for both limits on each grid. The mixture can halve the exponential exponent. All linear success exponents are zero. For R3, $1-u+u/M$ is between $\max(1-u,1/M)$ and twice that value. For either lower or upper limit this clips the exponent of $1-u$ at $\gamma$ in the exponential case and zero in the linear case, since $\log M/n$ converges. |
| Rate sets | Fourier and risk agree at every target. The mixture comparison transfers both endpoint sets and all their boundary memberships on both grids. |

A witness needs one exact table lookup and an $n$th root per legal cell, no integration or optimization, and two atoms per label. Listing all laws costs $O(M)$ exact-real operations, exponential in $n$ or linear in $n$ on the respective paths. Streaming needs constant auxiliary words in that model. An arbitrary table may be noncomputable. For a given experiment the criterion retains W4's parameterized one-draw integral, two $M$-dimensional Euclidean integrations and simplex and scalar optimizations. The countable set operations give no finite decision time or precision guarantee.

## Primary comparisons

* [Polyanskiy, Poor and Verdú, 2010 draft, Theorem 38, (187)–(191) and footnote 11, p. 37](https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf#page=37) give the erasure average-error converse and larger-alphabet extension. With alphabet and message count both $M$, the complete erasure event gives the stated lower bound. Repeating a label and equalizing errors on that event gives the one-cell minimax consequence.
* [Verdú and Han, §V, Theorem 7 and (5.1), p. 1153](https://web.mit.edu/6.441/www/reading/IT-V40-N4.pdf#page=7) characterize a channel's strong converse by equality of suprema over input processes. The present experiment can vary even with $M$ at fixed $n$. Their channel criterion does not prescribe the two full grids here.
* [Sierpiński, Fundamenta Mathematicae 2 (1921), 41–49, opening theorem](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/2/0/92439/sur-l-ensemble-des-points-de-convergence-d-une-suite-de-fonctions-continues) realizes arbitrary $F_{\sigma\delta}$ subsets of the line by continuous functions converging to zero on the set and diverging outside. The optional argument below uses only functions constant on prescribed half-open grids. I found no exact simultaneous minimax classification in these sources. No priority claim follows.

## Optional topological refinement, A25-P, sketch only

This section has no Lean declaration and plays no role in the verdict on R3 or R4. Work on $X=(0,\infty)$ in a single regime. Write $f_n(\gamma)$ for the table entry in the ceiling cell, temporarily filling the invalid linear cell with zero.

**Single target.** Each set of convergence to a given $x$ is $F_{\sigma\delta}$, a countable intersection of countable unions of closed sets. Remove the countable union $B$ of all row boundaries. On $X\setminus B$ every row is locally constant, so its closed tolerance tests are relatively closed. Intersecting a countable family of tail tests of this form has the stated complexity there by the region formula. The same holds for the set of convergence to some finite limit by the Cauchy criterion with all pairs of indices in each tail. Each relatively closed set is the trace of a closed set in $X$. The space $X\setminus B$ is $G_\delta$ and hence $F_{\sigma\delta}$. Intersect with it and restore any subset of $B$ by a countable union of singletons. This keeps $F_{\sigma\delta}$ by finite union and intersection.

Conversely let $D=\bigcap_k\bigcup_i F_{ki}$ for closed sets in $X$, with positive integer indices. Use the rows $n=4^j$. Cells refine exactly since an old upper endpoint $M/n$ becomes $4M/(4n)$, or $\log M/n$ becomes $\log(M^4)/(4n)$. Include the first linear cell for this construction. Diameters tend uniformly to zero, bounded by $1/n$ on either grid. For each $k\le j$ record the least $i\le j$ with $F_{ki}$ meeting the cell, or $j+1$ if none. Give that cell the maximum $p_j$ of $1/k$ for records that changed from its parent, counting new records as changed and using zero for an empty maximum. At a fixed point and $k$ the record stabilizes at the first closed set containing the point, or tends to infinity if none contains it. Indeed every fixed closed set missing the point eventually misses the whole cell. Thus $p_j\to0$ exactly on $D$. Fill all other rows with zero. Outside $D$ some $1/k$ occurs as a lower bound infinitely often and the other rows ensure divergence. To prescribe $x\in[0,1]$ on $D$, apply $s\mapsto x+(y-x)s$ with any other $y\in[0,1]$. This realizes every such individual set. R3 allows independent use on each regime.

**Compatibility for all targets.** A stronger description is possible in this sketch. The limit function $h$ on its convergence set $D$ has $h^{-1}(O)$ relatively $F_\sigma$ in $D$ for every relatively open $O\subseteq[0,1]$. Indeed the points that are boundaries for every sufficiently late row form a closed discrete set $P$ of positive integers for linear growth and logarithms of integers at least two for exponential growth. For the latter, two consecutive integral powers force $\exp\gamma$ rational, and one integral positive power then forces it integral. For a rational closed interval $J$ intersected with $[0,1]$ and contained in $O$, take the closure in $X$ of $\bigcap_{n\ge N}\{f_n\in J\}$. At points outside $P$ in this closure, infinitely many rows are locally constant at the point and must take values in $J$. Where the limit exists it belongs to $J$. Union these closures over $N$ and all such $J$, discard $P$ and restore precisely the desired points of $P$. The result is $F_\sigma$ and has the required trace on $D$, since a limit in $O$ is eventually in some such neighborhood $J$.

Conversely suppose $D$ is $F_{\sigma\delta}$ and $h$ satisfies this open-preimage condition. For each $k$, cover $[0,1]$ by relatively open intervals of diameter at most $1/k$ using a finite cover. Express each inverse image as a trace on $D$ of a countable union of closed sets in $X$. For this $k$ enumerate all these closed pieces together with the interval attached to each. On row $n$ and each cell, for every $1\le k\le n$ choose the first of its first $n$ pieces meeting the cell, if one exists. Take the longest initial segment of $k$ for which all choices exist and the interval closures have a common point. Use their least common point as the cell value $g_n$, or zero for the empty segment. At a point of $D$ each fixed choice eventually uses the first piece containing that point. Thus any fixed initial segment eventually works, and $g_n$ converges to $h$ there by the diameter bounds. To force divergence outside $D$, retain these values except at rows $2\cdot4^j$. On each such child cell use the parent value $g_{4^j}$ shifted by $p_j/2$ toward its farther endpoint in $[0,1]$, breaking ties toward one. The shift preserves the range and vanishes on $D$. Off $D$ the paired rows differ by a fixed positive amount infinitely often.

Consequently two prescribed endpoint sets can occur together if each is $F_{\sigma\delta}$ and each is relatively $F_\sigma$ in their union, provided they are disjoint. Use this union for $D$ and assign the corresponding binary values. Necessity follows by restricting the open-preimage condition to the two endpoint sets. In particular individual complexity and disjointness alone would allow positive rationals and positive irrationals, which fail the joint condition by the Baire category theorem.

## Verdict

I accept the mathematical scope of R3 and R4 at `c81c698` with no open scope objection. The joint verifier and clean repeat remain the coordinator's next checks. The optional A25-P argument is unverified and separate from the [board's](../BOARD.md#research-avenues) classification claim.
