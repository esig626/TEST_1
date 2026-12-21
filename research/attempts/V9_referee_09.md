# V9 · Referee report on pairwise overlap and finite optimization

**Accepted at `07789c2`.** The coordinator addressed both scope issues and improved the source link. Independent clean replay remains with the coordinator.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | [V9](../BOARD.md) / V9_referee_09, claim `45c1adf` |
| Agent and date claimed | referee, 2026-12-21 |
| Starting revision | `92cd58b02138a73977b3c36c5cf882a09b55b1c0575f541697f1570c34138cb0` |
| Exact question and method | Reconstruct [optimizer.md](../manuscripts/optimizer.md), challenge hypotheses and constants, compare the [frozen problem](../../Statement.lean), [brief](../BRIEF.md), source, replay and literature. |
| Dependencies and their verification status | [W9](W9_optimizer_01.md), [Streaming](../../Statement/Streaming.lean#L15-L79) at `e6d5475`, [joint replay](../logs/streaming-e6d5475.log). Prior reviews [A7](A7_scope_01.md), [A8](A8_methods_01.md) and [A10](A10_online_01.md). |

## Claims reviewed

The labels apply to the cited formal statements. I use the manuscript's notation, with $r$ the unrestricted minimax error, $S=1-r$, $B$ the full optimized mixture bound, $T$ the Fourier bound, and $p=M+2$.

| Claim ID | Label | Scope of the verified statement |
| --- | --- | --- |
| V9-A / W9-A | proved | [Lines 16–35](../../Statement/Streaming.lean#L16-L35). Every experiment, every reference probability, all weights and nonnegative vectors for normalization. The overlap identity needs no domination. Under domination, $r\le A\le M(M-1)r$ and $\mathbb E Hh_w=T_w$. Given $0\le20M^3\epsilon\le1$, $A/2\le\widehat A\le2A$ and $\lvert s-T\rvert\le\epsilon A$, the clipped endpoint $y$ satisfies `Approved`, $1-\sqrt S\le y\le r$ and $1-y\le3S$. |
| V9-D / W9-D | proved | [Lines 36–53](../../Statement/Streaming.lean#L36-L53). For $M\ge1$, any finite law on nonnegative vectors and $0<\eta\le1$, the smoothed mean direction has the four support and objective properties and the cap. A fixed map into $[0,M/\eta]^M$ within $\eta$ in each coordinate of this direction everywhere gives $\widehat P\in[P-4\eta,P+\eta]$ for $N\ge1$, $N\eta^3/M\ge\log M$. |
| V9-F / W9-F | proved | [Lines 54–64](../../Statement/Streaming.lean#L54-L64). Under the same data and horizon restrictions, the cap and tolerance are now required for each weight and individual draw. Repeated averaging with the same law bounds strict failure of $[P-6\eta,P+2\eta]$ by $2/(N\eta^2)$. |
| V9-G / W9-G | proved | [Lines 65–78](../../Statement/Streaming.lean#L65-L78). Ratio powers for every positive integer $J$ and natural $n,b$. Grid range for every $\beta\in[0,1]$, depth $d\ge0$ and real threshold and argument. Under the mean law of each frozen experiment, for every weight, $Y\le A$, $\beta^n A\le Y+M^2\delta$, $Z_w\le T_w$, $\beta^nT_w\le Z_w+\delta$ with $\delta=M^n\beta^d$. |

## Attempt history and objections

| Date and revision | Challenge | Finding and recommendation |
| --- | --- | --- |
| 2026-12-21, `92cd58b` | Read “gain accuracy” in the abstract as absolute approximation alone. | State $0<\eta\le1$ and specify a fixed gain map capped in $[0,M/\eta]$ with coordinatewise error at most $\eta$ at each weight and draw. For $M=1,\eta=1$ the true gain vanishes, whereas $b=-1$ would meet an uncapped absolute error condition and make the update undefined. Theorem 3 itself includes the restrictions. |
| 2026-12-21, `92cd58b` | Try to project the actual $T-y$ bound from the formal result. | The witness in [the proof](../../Statement/ProposalPrecision.lean#L22-L40) is the given experiment. The returned predicate admits any witness with the same $n,M,r,B$. Theorem 1 explains this. Qualify “all four results are parts of” in the formal record to distinguish what is returned from the bound checked inside the proof. No new lemma is needed to justify the mathematics in this manuscript. |
| 2026-12-21, `92cd58b` | Trace the joint proof through all cited modules. | The link to step starts at line 17. Extend to [lines 17–111](../../Statement/Multiplicative.lean#L17-L111) to include regret at line 80. This is an editorial suggestion. |
| 2026-12-21, `07789c2` | Rechecked the full manuscript diff against the same sources and replay. | The abstract now includes the fixed bounded gains and individual tolerances. The formal record distinguishes the actual witness proof from the existential output and links the whole regret argument. No outstanding objection. |

## Independent audit

### V9-A

The ordered double sum divided by two counts every unordered pair once. For $z\ge0$, retain the coordinate $w_i z_i$ at a largest **raw** coordinate $z_i$ in the lower estimate of the norm. Every other $w_jz_j$ is bounded by $\min(z_i,z_j)$. The upper estimate of the norm by its one-norm gives $0\le G_w\le H$. Zero $H$ permits at most one positive coordinate and forces zero deficit. The Lean zero quotient and the explicit convention agree.

The real derivatives in the [product density](../../Statement.lean#L77-L81) throw away the singular part. Each has integral at most one. Thus all products and pairwise minima are integrable, and the mass identity follows even without domination. A common law concentrated outside the support of $\mu$ could make every derivative zero while the true risk is positive. The manuscript imposes domination precisely before the risk comparison and the identity with $1-\mathbb E\|wx\|_p$. With domination, $\mathbb E w\cdot x=1$. The product law of each label then has density $x_i$, so a first-maximum rule incurs only errors contributed by overlaps incident to that label. Its largest error is bounded by $A$. In the other direction, integrating $x_i(1-K_i)+x_jK_i$ bounds the overlap by the sum of errors at $i,j$, since $K_i\le1-K_j$ when $i\ne j$. Every admissible rule works. Taking infima and summing costs $2\binom M2$ times the minimax risk, with no requirement of primal attainment.

The [power converse](../../Statement/PowerFinite.lean#L23-L29) is one minus the infimum of the integrated norm, equivalently $\sup_w T_w$ on this nonempty bounded range. Its [Fourier identity and estimates](../../Statement/PowerFourierTransform.lean#L176-L192) apply at this $p$. Subtracting $2\epsilon\widehat A$ removes at least $\epsilon A$ and at most $4\epsilon A$. Clipping gives $0\le T-y\le5\epsilon A\le r/(4M)$, including $A=0$ and $\epsilon=0$. Uniform guessing gives $S\ge1/M$. Therefore the margin $\sqrt S\,r/4$ absorbs $r/(4M)$ and the extra success loss is at most $S/4$. The factor three is safe. [Approved](../../Statement/ScorePrecision.lean#L12-L16) only existentially binds the [cell](../../Statement/FourierTests.lean#L39-L42). The actual $T$ occurs at lines 22–24 and 34–40 of the cited proof. A subsequent argument requiring the same experiment's exact Fourier score must retain this information.

### V9-D

The dual vector at $a\ne0$ has unit conjugate norm and pairs with $a$ to $\|a\|_p$. At zero the all-zero vector suffices. Subtract Hölder's inequality from the linear term to get an upper support, with equality at $u(w)$. No differentiability at zero is required. When $H=0$ both sides vanish. Nonnegativity and $u_i(w)\ge\eta/M$ give the bound $q_i\le M/\eta$ from $u(w)\cdot q\le1$. The pullback preserves this cap by convexity. Pairing with $v$ gives $u(v)\cdot q$. The smoothing loss is at most $\eta h_w\le\eta$. This handles $\eta=1$, $M=1$ and zero comparator weights. The finite vector $\pi$ may have zero entries, but its sum excludes an empty support.

For an independent derivation use unnormalized weights $a_{0i}=1$, $a_{t+1,i}=a_{ti}(1+\alpha b_{ti})$ and $C_t=\sum_i a_{ti}$. Their normalized ratios obey [the same update](../../Statement/Multiplicative.lean#L17-L31), including the pre-update dot product. The cap implies
$$
\alpha(1-\eta)\sum_{t<N}v\cdot b_t
\le\sum_i v_i\log a_{Ni}\le\log C_N
\le\log M+\alpha\sum_{t<N}D_t.
$$
The first inequality uses $\log(1+x)\ge x-x^2$ on nonnegative inputs. For the **mean** approximation, $v\cdot b_t\ge F(v)-2\eta$ and $D_t\le P+\eta$. Multiplication by $1-\eta$ loses at most another $\eta$ in the first lower bound since $F(v)\le1$. The horizon absorbs $\log M/\alpha$ at cost $N\eta$. Taking the supremum after summing yields the claimed lower side. The argument controls a value estimate. It gives no conclusion about the final weights.

### V9-F

One deterministic comparator within $\eta$ of the supremum works before any draws. Apply the preceding pathwise inequalities to the individual score at each draw. The three losses are $3\eta$ from the per-step comparison, $\eta$ from the horizon and $\eta$ from the comparator. This leaves $N\eta$ of room on the lower side. The upper side has only the gain error, with the same room left. The two centered increments are bounded by one and have zero mean conditional on the previous indices. Even an arbitrary fixed map of real weights causes no measurability problem on the finite history space. The two increments can depend on each other. Their separate sums of squares increase by at most two in conditional expectation. Thus strict failure implies the sum of their terminal squares exceeds $N^2\eta^2$ with probability at most $2N/(N^2\eta^2)$.

[The recursion](../../Statement/OnlineTail.lean#L10-L13) uses the same finite law at every node, adds the old weight's cost and applies a strict terminal test. Expanding it gives exactly the product-law probability of the stated event, with equality at endpoints counted as success. An average error guarantee for gains would not give the pathwise comparison. The exported probability concerns the supplied objective alone.

### V9-G

For $t<0$ the listed thresholds can increase. The definition still agrees with [first qualifying threshold](../../Statement/DensityGrid.lean#L9-L32). Only the finite-range statement uses arbitrary signed inputs. For actual densities, [the sum identity and cap](../../Statement/CertificateMean.lean#L35-L76) hold simultaneously on a set of full mean-law measure, hence in all finitely many positions almost surely. A first accepted level after a rejection gives the factor $\beta$. If no level qualifies, the input is below the last level. One small factor therefore caps the entire product by $M^n\beta^d$. The proof covers repeated levels, $\beta=0,1$ and $d=0$, including $0^0=1$ in the grid.

For $cx\le y+\delta\mathbf1$ with nonnegative vectors and constants, choose the dual vector at $wy$. The coefficients $w_i(1-d_i)$ are nonnegative and sum to at most one. This explains the single $\delta$ for the deficit and one $\delta$ per pair for the mass. Reverse the comparison with zero loss for $\tilde x\le x$. All terms are integrable by the original product densities. A simple stress case is identical laws with $d=0$, so all rounded coordinates vanish for $M\ge2$. The integral of the full deficit is then zero, whereas replacing its linear term by one would give one. Finally $1-\beta=1/(J+1)\le1/J$ and $(1+1/J)^J\ge2$ give the two ratio powers even at zero exponents.

## Primary comparisons

* As context for the proposal, [Sbert and Elvira, equations (2.3)–(2.5) and §2.1](https://arxiv.org/pdf/1903.11908#page=4) discuss denominators formed by a mixture of proposal densities. For $A>0$, normalize each positive-mass pair minimum and mix with weights equal to its mass divided by $A$. This gives the denominator $H/A$ almost everywhere. The uniform control of the normalized deficit and the minimax tolerance require the additional inequalities of V9-A.
* [Muga and van der Zee, Example 2.6, equation (2.4), p. 13](https://arxiv.org/pdf/1511.04400#page=13) give the duality functional with factor $\|a\|_p^{2-p}$. On disjoint unit intervals and nonnegative coefficients, division by $\|a\|_p$ gives precisely $d$ away from zero. The origin is handled directly.
* [Cesa-Bianchi, Mansour and Stoltz, §3, Lemma 2 and equations (6)–(7), pp. 8–9](https://arxiv.org/pdf/math/0602629#page=8) give the Prod update and quadratic correction for each action. The paper's lower payoff requirement is met by $-1/(2\alpha)$ since gains are nonnegative. Taking their step equal to $\alpha$, use $\alpha b_{ti}^2\le\eta b_{ti}$ and average the action bounds against $v$. The regret argument is a consequence. The smoothing and gain approximations are additional steps.
* [Cesa-Bianchi, Conconi and Gentile, §2, Lemma 1, PDF p. 3](https://papers.nips.cc/paper_files/paper/2001/file/01931a6925d3de09e5f87419d9d55055-Paper.pdf#page=3) center the loss of a predictable hypothesis against its conditional mean and apply Hoeffding–Azuma. V9-F uses the same centering principle and a second-moment bound for two processes.
* [Bhattacharyya et al., §5, Definition 7 and Algorithm 1, pp. 5–6](https://arxiv.org/pdf/2502.10527#page=5) use conditional means of intermediate ratio variables on geometric bins for a pair of product distributions. V9-G rounds every density downward before products using a common reference. Their algorithm's computational guarantee does not transfer through this analogy.

The cited locations are accurate. These comparisons establish no priority claim.

## Tightness, cost and limits of the claim

Fix an array and take any $\gamma>0$, restricting the linear path to admissible rows. For the conditional comparisons below require V9-A's hypotheses at each relevant cell, eventually for asymptotic conclusions. The benchmark uses the entire frozen optimization. See [F1](W1_coord_01.md), [the success gap](W3_coord_03.md) and [the Fourier comparisons](W4_coord_04.md).

| Test | Full mixture $B$ | Conditional endpoint $y$ |
| --- | --- | --- |
| Finite | $1-\sqrt S\le B\le r$ | $1-\sqrt S\le y\le r$, hence $1-\sqrt{1-B}\le y\le1-(1-B)^2$. |
| Error exponent | Both lower and upper limits agree with $r$ on both paths. | The same on the exponential and linear paths since $r/2\le y\le r$, including exact zero with $-\log0=+\infty$. |
| Success exponent | The exponential path permits factor-two loss. Both limits vanish on the linear path. | Both limits agree with the true success exponents on the exponential path by $S\le1-y\le3S$. Both vanish on the linear path by $S\ge1/M$. |
| Rates | Both limit sets and their boundary memberships agree with those of $r$ on each path. | The same for each path subject to eventual accuracy for each rate in question. V9-F alone supplies no such joint event. |

The finite optimization takes $D$ vectors of length $M$, $D$ masses and $M$ nonnegative weights with one normalization. For $m=M$ the horizon is at least $\max(1,\lceil m\log(m)/\eta^3\rceil)$. Adding the requirement $N\ge2/(\xi\eta^2)$ suffices for failure at most $\xi>0$ in V9-F. At fixed $\eta,\xi$ and increasing $m$ the resulting minimum sufficient horizon grows as $\Theta_\gamma(ne^{n\gamma})$ for $m=\lceil e^{n\gamma}\rceil$ and $\Theta_\gamma(n\log n)$ for $m=\lceil n\gamma\rceil$. Each step uses a mean gain call or one fresh vector and one individual gain call. The gain tolerance alone gives no scale accuracy for $T$. The sufficient normalized tolerance in V9-A is $1/(20m^3)$, with the absolute scale determined by $A$.

The single-observation grid has at most $(d+2)^m$ joint slots in either substitution. Supplying the objective, controlling $\widehat A P-T$, representing arbitrary reals, sample generation, precision, work and memory are separate issues. The grid adjusts the integrals at each weight without supplying such access. These results give neither an impossibility theorem nor a complete evaluation method or sample-size decision. See [T13](T13_coord_10.md), [T16](T16_coord_11.md), [T19](T19_coord_13.md) and [T27](T27_coord_17.md) for follow-up work outside this review.

## Independent exact diagnostic

No numerical evidence is needed for the manuscript. I tested the fresh-draw restriction with $M=2$, $\eta=1/8$, $N=1024$, vectors $(1,1)$ and $(0,0)$ of probabilities $1/4$ and $3/4$. Uniform weights maximize the score by convexity of fourth powers. At uniform weights use the constant gain $1/2$ on the first vector and zero on the second, extending by exact gains elsewhere. The exact first gain is $1-2^{-3/4}$, within tolerance by fourth powers. The weights stay uniform. Thus $P=(1-2^{-3/4})/4$ and $\widehat P=k/(2N)$ for $k$ first-vector draws. The horizon condition holds because $\log 2<1$. A strict error requires $k\ge720$. Reusing one draw for the entire run would give failure probability $1/4$, above $1/8$. The exact independent binomial sum is below $1/8$. This tests the consequences of changing the sampling assumption. Separately I compared a recursive grid scan with explicit thresholds, including signed inputs and both endpoint ratios. The following Python 3.14.10 code printed `720 1/8 True` and `1845`, exit 0.

```python
from fractions import Fraction as Q
from math import comb
from itertools import product
N=1024
eta=Q(1,8)
assert N*eta**3/2==1
assert Q(1,2)**4<Q(1,8)<Q(5,8)**4
k=next(k for k in range(N+1) if (2-Q(2*k,N))**4<Q(1,8))
p=Q(sum(comb(N,j)*3**(N-j) for j in range(k,N+1)),4**N)
bound=2/(N*eta**2)
assert 0<p<bound<Q(1,4)
print(k, bound, p<bound)
count=0
for t,b,d,x in product((-2,0,2),(Q(0),Q(1,3),Q(1)),range(5),[Q(j,9) for j in range(-20,21)]):
    y=next((t*b**i for i in range(d+1) if t*b**i<=x),0)
    a=t
    for i in range(d+1):
        if a<=x:
            break
        a*=b
    else:
        a=0
    assert y==a
    if 0<=x<=t:
        assert 0<=y<=x and (y>=b*x or x<=t*b**d)
    count+=1
print(count)
```

## Formal verification and outcome

| Claims | Exact type, module and declaration | Source and reproduction | Archived result |
| --- | --- | --- | --- |
| V9-A, V9-D, V9-F, V9-G | [`Statement.Streaming`, `MinimaxTesting.streaming`](../../Statement/Streaming.lean#L15-L79), all conjuncts as identified above | `e6d54751e28e28951636cb60de9268a63b46d5d1851686dbfeaf93e30be90d79`. `bash scripts/verify.sh theorem Statement.Streaming MinimaxTesting.streaming` with the [pinned environment](../ENVIRONMENT.md), Lean 4.37.0-rc1. | [Log](../logs/streaming-e6d5475.log) records intact frozen files, only `propext`, `Classical.choice` and `Quot.sound`, Lean acceptance, Lean4Lean checking 53,559 declarations and exit 0. |

Following local imports from the target gave 54 source files including the frozen statement. These matched byte for byte between `e6d5475` and `92cd58b`. No such source changed at `07789c2`. I independently compared the frozen inputs with `0110369` and their SHA-256 entries. I inspected the recorded replay without launching Lean. The [revised preprint](../manuscripts/optimizer.md) at `07789c29d086d0836aa07a657621268edc1caee1d8ad9a9327c2df3282c9e808` passes referee review. The coordinator's clean repeat remains separate.
