# A2 · Independent audit of F1, finite power comparisons and X1

[Board](../BOARD.md) · [Frozen statement](../../Statement.lean#L120-L129) · [F1](F1_formal_01.md) · [T1](T1_construct_01.md) · [X1](X1_coord_01.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A2_refcheck_01 · A2 |
| Agent and date claimed | refcheck · 2026-12-21 |
| Starting revision | `a0bfb55`, published in `7f9735b` |
| Exact question and method | Independently audit F1 at `39492f2`, finite power norm comparisons at `5ee0705` and X1 at `3544ab0`. Extend the audit to T3 at `889f4f5` and X1 at `9d3fb37`. Reconstruct proofs, seek counterexamples, inspect types and check primary sources. |
| Dependencies and their verification status | The coordinator handles axiom checks and kernel replays. This is a mathematical and source audit. The additional A2-G and A2-R arguments below need another auditor. |

Write $r=e_n^\star$, $S=1-r$, $b$ for the full frozen mixture and $t$ for the converse defined by integrating the weighted power norm at $p=M+2$. Each family indexed by all admissible $(n,M)$ is held fixed while varying $\gamma>0$. No monotonicity across rows is assumed.

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| A2-F | For every frozen experiment in every universe the full `MixtureTheorem` holds, including the minimum for every dominating probability. | sketch | Independent derivation below, source of F1 matches | F1 |
| A2-P | For every such experiment, every dominating probability and every real $p\ge1$, $S\le1-t_p\le\min(S^{1-1/p},M^{1/p}S)$. At $p=M+2$, $1-\sqrt S+\sqrt S\,r/4\le t\le r$ and $1-t\le2S$. | sketch | Integrated interpolation and minimization below | F1-D, T1-B finite part |
| A2-X | For every legal triple and every $\varepsilon\in[0,1]$, the finite comparisons and implications of `comparison` hold. For every eventually legal sequence of triples its three exponent pairs and both pairs of endpoint equivalences hold. | sketch | Scope checked below | F1, T1-B finite part, `Transfer`, X1 |
| A2-M | For every frozen experiment and probability μ the two-limit formula agrees with the weighted integrated power at every positive integer order. Its risk comparisons at order M+2 require domination. | sketch | Transform audit below | T3-A through C, X1 at `9d3fb37` |
| A2-G | There are two fixed arrays with identical full scalar mixture bounds and identical scalar bounds from optimal binary tradeoffs restricted to mixtures at every admissible $(n,M)$. At every exponential rate their true success exponents are $\gamma$ and $\gamma/2$ respectively. | sketch | Group disclosure stress test below | New here, separate audit required |
| A2-R | For every frozen experiment, permitting all common sample laws in place of mixtures makes either the binary-tradeoff or full Rényi converse equal to $r$. | sketch | Normalized weighted maximum below | F1-D, F1-H. Separate audit required. This is also a consequence of the all-auxiliary comparison in T1-A with $p\to\infty$. |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `7f9735b` | Read the frozen proposition and supplied sketch. Checked `39492f2` with Sion duality, binary data processing and a separate second-moment argument. | No mathematical objection to F1. | The supplied sketch's quotient needs a convention on the zero-density set. The Lean posterior handles it. | No regularity, attainment of minimax rules or strict positivity assumptions needed. |
| 2026-12-21, `5ee0705` and `3544ab0` | Tested power inequalities at $p=1$, zero vectors, singular laws and coincident labels. Checked X1 with zeros, alternating sequences and arbitrary early rows. | No mathematical objection to the stated finite and transfer results. | Product integrals remain. X1 does not identify the exponent of $1-b$. | Comparisons for every eventual choice of legal triples. |
| 2026-12-21, `3544ab0` | Tried to break F1 by overlapping binary acceptance regions and then replacing the Rényi estimate by the optimal binary tradeoff. | A2-G preserves F1 but falsifies universal preservation of the exponential success rate even after this replacement. | A common mixture weights a rare disclosure too lightly. | A2-R restores equality at the price of the original product calculation. |
| 2026-12-21, `889f4f5`, `9d3fb37`, `790ef46` | Checked root iteration, mixed moments, cap removal, revised triple definition and truncation cost. | No mathematical objection. | The two limits do not give a finite formula or polynomial cost. | A2-M and updated A2-X. |

## Independent audit

### F1 at `39492f2`

**Duality.** Put $P_i=R_i^{\otimes n}$ on the entire product measurable space. Components of a rule are integrable since they lie in $[0,1]$. Summing the off-diagonal probabilities gives $1-P_i K_i$. The attainable vectors $a=(P_i K_i)_i$ form a nonempty convex subset of $[0,1]^M$ by constant rules and randomization. Thus

$$S=\sup_a\min_i a_i=\sup_a\min_{w\in\Delta}w\cdot a=\min_{w\in\Delta}\sup_a w\cdot a.$$

The minimax interchange uses the compact simplex. Attainment follows independently because the supremum is 1-Lipschitz in the $\ell_1$ distance. The code instead separates the attainable errors from the strict lower orthant. This works for a nonclosed attainable set. A negative coefficient would make the functional unbounded above on the orthant, and a zero normal would contradict strict separation on the open side. The constant vectors strictly below $r$ force the normalized separating level to be at least $r$.

For any dominating $\mu$, the density $a_i^{(n)}$ is the product of the individual densities, by checking rectangles then using uniqueness of finite measures. Infinite versions are confined to null sets since the laws have unit mass. The real conversion in the frozen definition chooses zero there. A deterministic rule selecting the first maximizer of $w_i a_i^{(n)}$ is measurable by finitely many inequalities and attains the weighted optimum. The source splits every tie uniformly, including points where all entries vanish. This is also valid. The maximum is bounded by the weighted sum, an integrable density.

**Converse.** For $P,Q$ on the sample space and a randomized binary test $f$, write $u=P f$, $v=Q f$ and $s=1-\varepsilon\le u$. Applying Rényi data processing to the binary output gives, when the corresponding divergence is finite,

$$e^{(\lambda-1)D_\lambda(P\Vert Q)}\ge u^\lambda v^{1-\lambda},\qquad
e^{(\lambda-1)D_\lambda(Q\Vert P)}\ge (1-v)^\lambda(1-u)^{1-\lambda}.$$

For a positive numerator the denominator must be positive in the finite direction. A zero numerator gives the corresponding test bound trivially. Rearranging bounds each contribution above by $v$. In an infinite direction the forward contribution is zero and the reverse contribution is $-\infty$ since $\varepsilon>0$. The Lean proof obtains these same inequalities by extended Hölder, without dividing by a possibly infinite moment. One-sided absolute continuity suffices separately. In particular, zero mixture weights never license assuming $P_i\ll Q$.

Take $f=K_i$ for each label. Each inequality holds for every order and direction before summing, and the same $Q$ gives $\sum_i QK_i=1$. Only then take the supremum over weights. Constant rules show that $\varepsilon=1$ is feasible. For any rule of risk $x<1$, every $\varepsilon\in(x,1]$ is feasible, so $b\le x$ even if $x=0$. Taking the infimum proves $b\le r$ without inserting zero into the tolerance domain.

**Accuracy.** Take minimizing weights $w$ and $Q=\sum_i w_iP_i$. On $I=\{i:w_i>0\}$ write $h_i=dP_i/dQ$. From $w_i P_i\le Q$ we have $h_i\le1/w_i$ almost surely. Thus $H_i=Q(h_i^2)$ satisfies $1\le H_i\le1/w_i$. Dropping only nonnegative terms, admissibility implies $s^2\sum_{i\in I}1/H_i\le1$. Cauchy–Schwarz gives

$$s^2=s^2\left(\sum_{i\in I}w_i\right)^2
\le\sum_{i\in I}w_i^2 H_i
=\int\sum_{i\in I}(w_i h_i)^2\,dQ
\le\int\max_{i\in I} w_i h_i\,dQ=S.$$

Indeed $\sum_{i\in I}w_i h_i=1$ almost surely. Changing density back to $\mu^{\otimes n}$ leaves the maximum zero wherever the mixture density vanishes, up to a null set. The code instead realizes the middle sum as posterior-rule success. Its measurable fallback normalizes the rule everywhere. Only positive weights require a reciprocal identity. For zero weights the square argument uses nonnegativity alone. Finally $1-\sqrt S-r/2=(1-\sqrt S)^2/2$.

**Challenges.** For identical laws all divergences vanish, each optimized summand is $s$ by taking $\lambda\to\infty$, and $b=r=1-1/M$. Pairwise singular laws give $r=b=0$ by a measurable perfect rule, even though zero is excluded from the infimum domain. To test a nontrivial infinite moment take $P$ uniform on $(0,1)$ and $Q$ of density $2x$ there. Both absolute continuities hold, but $\int(dP/dQ)^2dQ=\infty$ while the reverse moment is finite. The forward term vanishes and the reverse proof survives. The order-two accuracy proof requires finiteness only on positive-weight labels, for which this pathology is excluded by $w_iP_i\le Q$.

### Finite power comparison at `5ee0705`

For $u_i\ge0$, $m=\max_i u_i$ and $q=\sum_i u_i$, the power sum lies between $m^p$ and $\min(m^{p-1}q,Mm^p)$. The all-zero case is direct and $p=1$ gives the sum. If $\int q=1$, integration and Hölder for $p>1$ give $\int\|u\|_p\le(\int m)^{1-1/p}$. Equivalently apply concavity of $z^{1-1/p}$ under the law $q\,d\mu$ to $m/q$, set to zero on $q=0$. No sigma-finiteness of the base measure is required for this second derivation. In the source, $q\le M m$ proves positivity of $\int m$ before weighted AM–GM. The bound by $M^{1/p}m$ proves integrability. Thus no Bochner integral silently defaults to zero.

Use $u_i=w_i a_i^{(n)}$. Every power integral is at least $S$. Evaluating at a minimizer of the weighted maximum gives both upper bounds on the infimum. No common optimizer of the two objectives is assumed. At $p=M+2$, $M\le2^{M+2}$ and $p\ge4$ imply
$$\sqrt S-S^{1-1/p}\ge\sqrt S(1-S^{1/4})\ge\sqrt S(1-S)/4.$$
The last step factors $1-S$ into $1-S^{1/4}$ and a sum of four terms bounded by one. Coincident laws saturate both integrated upper bounds at uniform weights. Singular laws force $t_p=0$. The source proves comparisons for each supplied dominating probability. It does not assert the power infimum is attained or express it by single-observation integrals.

### X1 at `3544ab0`

The source quantifies over **eventually** realizable triples, so $n=0$ and initial linear rows with $M<2$ have no effect. For each fixed universe the witness in `Row` may vary in space, measurable structure, laws, size, and dominator with $n$. Given a particular $E,\mu$ and domination proof one can directly supply those witnesses with three reflexivity proofs. `row_exists` constructs the uniform average of the individual laws in the proof. Its type alone asserts existence of some realized $t$ at the two specified scalar values. It does not bind that existential's hidden experiment to $E$ or prove uniqueness of $t$.

The hypothesis $x\le y\le2x,\ y\le1$ forces $x\ge0$ and simultaneous zeros. At a zero both rates are $\infty$. Otherwise, for positive $n$, the rate of $x$ is between the rate of $y$ and that rate plus $\log(2)/n$. Eventual comparison and a vanishing additive term preserve each lower and upper limit in the extended nonnegative reals. An alternating sequence of exact zeros and $e^{-n}$ has lower limit one and upper limit infinity, unchanged under doubling on the positive rows. This checks a case where subtracting extended rates would be invalid.

For $v=b,t$, accuracy is equivalent to $0\le v\le r\le1-(1-v)^2$. Consequently $v\le r\le2v$ and $S\le1-v\le\sqrt S$. This yields the two endpoint equivalences and the four implications in `thresholds` by elementary monotonicity, including both tolerance endpoints. A2-P gives $S\le1-t\le2S$. Combining the intervals also gives $1-\sqrt{1-b}\le t\le1-(1-b)^2$. The three matches are errors of $b,r$, errors of $t,r$, and successes of $r,t$. There is no match asserted for the success of $b$ against $r$. Rates and their boundaries agree by pointwise application to every $\gamma$ in each law. The theorem contains neither a classification of those sets nor an assertion that a threshold exists.

### Extension to [T3](T3_construct_02.md) at `889f4f5` and X1 at `9d3fb37`

**A2-M, sketch.** For any experiment, probability $\mu$, positive integer $p$ and weights, the two-limit transformed power equals the integrated power at order $p$. At $p=M+2$ the transformed converse therefore has all the A2-P and A2-X properties whenever $\mu$ dominates the individual laws. The revised `Row` uses this transform directly. The other quantifiers and the threshold and limit conclusions above are unchanged.

Independently, let $C=b'+1$ for a nonnegative integer $b'$, $f_i=\min(r_i,C)/C$ for the individual real density versions, and $Z=\sum_i(w_i\prod_{\ell=1}^n f_i(X_\ell))^p$ with independent $X_\ell$ of law $\mu$. Then $0\le Z\le\sum_iw_i=1$. The ordered expansion has exactly

$$\mathbb E[Z^j]=\sum_{i_1,\ldots,i_j}\left(\prod_{a=1}^j w_{i_a}^p\right)\left(\int\prod_{a=1}^j f_{i_a}^p\,d\mu\right)^n.$$

This includes the empty tuple with value one. Dependence among the labels at a single observation is retained. Termwise multiplication of separate expectations for the factors inside that integral would fail.

For $0\le z\le1$ let $y=z^{1/p}$, $x_0=0$ and $x_{k+1}=x_k+(z-x_k^p)/p$. If $0\le x_k\le y$, factor $y^p-x_k^p$ to get $0\le y^p-x_k^p\le p(y-x_k)$. Thus the iterates increase to a fixed point in $[0,y]$, necessarily $y$. Domination by one passes the first limit through expectation. Scale by $C^n$ **after** this limit. The scaled integrands become the norms of the weighted products of the capped densities. They increase to the original integrand and are bounded by the integrable sum of weighted uncapped product densities. This remains true for unbounded real versions since a finite product of independent integrable nonnegative variables is integrable. A singular component can make the uncapped real density integrate to less than one, which does not affect equality of the two expressions. The subsequent risk comparison explicitly assumes domination.

The source justifies both `limUnder` calls by genuine convergence, with the cap removed **second**. The infimum over weights is applied to identical functions. There is no interchange of the two limits or of a limit and an infimum. Checking only the old `3544ab0` replay would miss this change to the definition of a row.

### Primary sources and scope

* [Sion, *On general minimax theorems*, p. 174, corollary following Theorem 3.4](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf#page=5) gives the interchange with only one compact set. Attainment here also uses continuity of the support function on the simplex.
* [Polyanskiy and Verdú, proof of Theorem 1, (34)–(35)](https://arxiv.org/pdf/1309.0141#page=5) use the common auxiliary and summed binary costs for codewords. [Van Erven and Harremoës, Theorem 1 and Example 2, (13)](https://arxiv.org/pdf/1206.2459#page=5) give Rényi data processing including randomized channels. [Bruno, Vandenbroucque and Esposito, Theorem 1, (5)](https://arxiv.org/pdf/2601.09550#page=3) give the binary terms under mutual absolute continuity and an interior tolerance. [Their later Theorem 1, (14)](https://arxiv.org/pdf/2609.27617#page=6) adds a finite parameter and can strengthen a binary bound. A2-G below even considers the optimal binary costs.
* [Sason and Verdú, (15), (21), (129), Theorem 7, (135), and (165)](https://arxiv.org/pdf/1701.01974) identify the fixed-weight posterior norm and maximum and their error bounds. Theorem 7 imposes positive posteriors. The direct inequalities above also cover zeros. Their Theorem 11 and (177) sharpen the interpolation side. A2-P is a minimax consequence of elementary norm bounds and F1-D.
* [Merhav and Sason, Corollary 1, (12)](https://arxiv.org/pdf/2005.05795#page=5) give a related fractional-moment representation via the Laplace transform. Computing the transform of $Z$ would itself need justification. The source here reconstructs the fractional moment from ordered mixed moments by an explicit polynomial iteration.
* [Vazquez-Vilar et al., Theorem 1, (13)–(15)](https://arxiv.org/pdf/1411.3292#page=4) give the normalized weighted maximum as an optimal auxiliary in a Bayesian joint binary test. A2-R uses the same density with least-favourable weights in a minimax summation. None of these citations alone states the complete frozen proposition, A2-G, or the two-limit evaluation and all sequence tests. No priority claim is made.

## Impossibility and recovery

### A2-G · Group disclosure stress test

This is a separate proposed disproof of the assertion that **the full mixture or its exact binary refinement always preserves both true success exponents under exponential growth**. It also challenges recovery from both optimized scalars together. No new assumptions on the frozen target are used.

Define $\beta_s(P,Q)=\inf\{Q f:0\le f\le1,\ f\text{ measurable},\ P f\ge s\}$ and define $b_{\rm bin}$ by replacing each optimized summand of the frozen expression by $\beta_{1-\varepsilon}(P_i,Q_w)$, retaining all common mixtures. F1-H applied to any such $f$ gives the original summand at most this infimum. Conversely a single legal rule at tolerance $\varepsilon$ gives binary costs summing to at most one. Hence $b\le b_{\rm bin}\le r$ by the same infimum argument as F1-C.

For every $n\ge1$ and $M\ge2$ put $d=\lceil\sqrt M\rceil$ and $k=\lceil M/d\rceil\le d$. Partition the labels into successive groups of size $d$ except possibly a smaller last group. Denote the sizes by $m_g$, so some $m_g=d$.

1. **Array A.** Each individual observation under a label in group $g$ is $g$ with probability $1-(1-1/d)^{1/n}$ and a common null symbol otherwise. Thus under the product law, group disclosure occurs with probability $1/d$. A legal rule can always guess uniformly. On the other hand its minimum success is bounded by its uniform average. On the all-null outcome the sum over labels of their correct decision weights is one. On the disclosure event each group's labels have identical laws and their decision weights sum to at most one, hence contribute at most $1/d$ per group to the sum of successes. Therefore
   $$1/M\le S_A\le(1-1/d+k/d)/M\le2/M.$$
2. **Array D.** Each observation reports $g$ deterministically. Uniform guessing within the reported group gives minimum success $1/d$. Averaging within a largest group proves $S_D=1/d$.

For A and arbitrary weights, denote the total mass on group $g$ by $W_g$. At $s=1/d$ each label in $g$ may use the binary indicator of disclosure of $g$, giving true selection probability $s$ and auxiliary cost $W_g/d$. The sum is at most $\sum_g m_gW_g/d\le1$. These overlapping tests need not be a joint rule. For D the binary test $1/d$ times the indicator of report $g$ has the same properties. Thus $b_{\rm bin}\le1-1/d$ in both arrays, including zero group weights.

For the opposite inequality choose a mixture supported on one label in a largest group. For its $d$ identical laws the forward divergences vanish. If $s>1/d$, take $\lambda$ sufficiently large that $d s^{\lambda/(\lambda-1)}>1$. Every other summand is nonnegative. This contradicts admissibility for the original mixture. Consequently **$b=b_{\rm bin}=1-1/d$ exactly on both arrays**.

On either growth law the scalar tables agree even if the entire tables and unlimited computation are available. On the exponential paths the true success exponents differ as claimed. Every successful method must recover a distinction between A and D beyond those scalars. Within this pair the one-observation probability of the null symbol distinguishes them. No necessity of that particular statistic or sufficiency for arbitrary experiments follows. This strengthens the scalar ambiguity direction of [I1.1](I1_obstruction_01.md) to two scalars together using a different pair. It does not exclude richer access, including the whole collection of binary tradeoff curves.

### A2-R · Recovery with arbitrary common auxiliary laws

Let $w$ attain the dual minimum and let $\nu$ dominate the sample laws. One may take $\nu$ to be the product of the uniform average of the individual laws, so F1-D applies. With $a_i=dP_i/d\nu$, define $Q_*$ by density $\max_i w_i a_i/S$. Here $S\ge1/M$ by uniform guessing. Then $Q_*\ge(w_i/S)P_i$, so every binary cost at success $s$ is at least $w_i s/S$. The summed constraint requires $s\le S$. The same holds for the Rényi summands since on positive weights $dP_i/dQ_*\le S/w_i$ implies $D_\lambda(P_i\Vert Q_*)\le\log(S/w_i)$ by bounding the power $\lambda-1$ and integrating the remaining density. Letting $\lambda$ increase gives a forward supremum at least $w_i s/S$. A zero weight needs only nonnegativity. Conversely the rule argument works for every common law. Both enlarged converses therefore give $r$. The normalization already uses the true success and a product integral, so this is an information comparison only.

### Independent arithmetic checks

No numerical results were premises of F1, the power inequalities, T3's identities or X1. To check indexing of partial groups in the new A2-G sketch, this optional exact-rational enumeration on `3544ab0` exited 0 and printed `63 343`. It checks the group budgets at simplex vertices for a finite range, independently of the asymptotic argument.

```python
from fractions import Fraction as F
from math import isqrt
rows = probes = 0
for M in range(2,65):
    d = isqrt(M - 1) + 1
    k = (M + d - 1)//d
    m = [min(d, M-j*d) for j in range(k)]
    q = F(1,d)
    assert max(m)==d and sum(m)==M and k<=d
    assert F(1,M)<= (1-q+k*q)/M <= F(2,M)
    for a in range(k):
        W = [int(a==j) for j in range(k)]
        assert sum(m[j]*W[j]*q for j in range(k)) <= 1
        assert sum(m[j]*W[j] for j in range(k)) <= d
        probes += 1
    rows += 1
print(rows,probes)
```

## Tightness and cost

| Test | Full mixture and $b_{\rm bin}$ compared with $r$ | Transformed $t$ compared with mixture and risk | Evidence or remaining gap |
| --- | --- | --- | --- |
| Finite sample guarantee for every admissible $n,M$ | $1-\sqrt S\le b\le b_{\rm bin}\le r$ | $1-\sqrt S+\sqrt S\,r/4\le t\le r$, $1-\sqrt{1-b}\le t\le1-(1-b)^2$ | A2-F, A2-G, A2-M |
| Error decay | Both regimes have equal lower limits and equal upper limits for $b,b_{\rm bin},r$, including infinite values | Both regimes have equality of the corresponding lower and upper limits for $t,b,r$ | A2-X, sandwich of $b_{\rm bin}$ |
| Success decay | In the exponential regime each lower and upper limit lies between half and all of its true counterpart. A2-G attains the half ratio on A and equality on D. In the linear regime both limits vanish for all arrays from $S\ge1/M$. | Both regimes have matching lower and upper limits for $1-t$ and $S$. On A with exponential growth these limits differ from the mixture's. | A2-G needs separate audit, A2-X imposes no equality for $1-b$. |
| Reliable rates and strong converse rates | In each regime both sets coincide with their counterparts for $r$, including every boundary decision. A and D have no reliable rates and all positive rates are strong. | In each regime both sets for $t$ coincide with those for $b,r$, also on their boundaries. | A2-X covers transfer. Classification of arbitrary sets is separate. |

**Audit of the cost estimate in [T3-D](T3_construct_02.md#t3-d-precision-and-deterministic-cost) at `790ef46` (sketch).** The exact transform is countably infinite even for fixed $n,M$. With $\mu$ the uniform average, $R_i\le M\mu$ makes $C=M$ sufficient almost surely. For root error $e_k=y-x_k$, the recurrence gives $e_{k+1}\le e_k-e_k^p/p$. Summing yields $e_k\le(p/k)^{1/p}$. Thus $k=\lceil p(4M^n/\tau)^p\rceil$ gives scaled truncation error at most $\tau/4$. For $p=M+2$ the degree $D=p^{k-1}$ follows from the leading term. There are $\sum_{j=0}^D M^j$ ordered entries or $H=\binom{M+D}M$ grouped entries including the known constant term.

The absolute coefficient sum is bounded by $3^{(p^k-1)/(p-1)}\le2^{4D}$ by applying the recurrence to the coefficient 1-norm. The same exponent $(p^k-1)/(p-1)$ on $p$ clears denominators. For mixed moments clamped into $[0,1]$, the $n$th power multiplies absolute error by at most $n$ and the weights for each degree total at most one. Thus the proposed $s=\lceil\log_2(4nM^n/\tau)\rceil+4D$ fractional bits cover signed cancellation. An exact rational grid of denominator $N=\lceil8M/\tau\rceil$ has at most $(N+1)^M$ candidates. The integrated objective changes by at most the weight 1-distance, since each density has mass one. Grid loss, input inaccuracies, truncation and final rounding each fit within $\tau/4$.

These bounds concern an oracle delivering mixed moments at that precision including density preparation. They do not bound the oracle cost. Set $a=\log_2(1/\tau)\ge2$ integral and $J=p(n\log M+a)$. A2-G itself is an information obstruction even allowing exact optimized scores and unlimited processing.

| Quantity | General $n,M$ | $M_n=\lceil\exp(n\gamma)\rceil$ | $M_n=\lceil n\gamma\rceil$ |
| --- | --- | --- | --- |
| T3 formula size and law inputs | Infinite exact expansion. At truncation $H\le(D+1)^M$ mixed monomials with $D=\exp(\exp(\Theta(J)))$. | Infinite exact. Truncation uses $J=\Theta_\gamma(e^{n\gamma}(n^2+a))$. | Infinite exact. Truncation uses $J=\Theta_\gamma(n(n\log n+a))$. |
| Free parameters and constraints | $M$ weights, $M+1$ constraints, two integer limits. | $O(e^{n\gamma})$ weights and constraints | $O_\gamma(n)$ weights and constraints |
| Bit work, precision and memory for truncation | Work outside the oracle bounded by $H(N+1)^M\operatorname{poly}(D,n,M,a)$ and storage by $H\operatorname{poly}(D,n,M,a)$ with $s$ input bits per moment. | All three bounded above by $\exp(\exp(O_\gamma(e^{n\gamma}(n^2+a))))$. | All three bounded above by $\exp(\exp(O_\gamma(n(n\log n+a))))$. |

A fixed absolute tolerance cannot certify all tests. If $|\hat t-t|\le\tau$, using $\max(0,\hat t-\tau)$ loses at most $2\tau$. Taking $\tau\le r/(16M)$ for $r>0$ fits the finite margin since $S\ge1/M$, and increases the success bound to at most $(2+1/8)S$. For $r=0$ this lower output is always zero, but a stopping rule waiting for a positive estimate may never terminate. This cost audit supplies no general lower bound. A2-R would require a normalized weighted maximum on the full product space and falls outside the computational goal.

## Formal verification

I inspected the types and proofs using `git show REV:Statement/File.lean`. The frozen statement, checksum list, scripts and pinned toolchain files had no diff between `0110369` and `9d3fb37`. A source scan for placeholders does not establish the transitive axiom list. See [environment](../ENVIRONMENT.md) for Lean 4.37.0-rc1, Mathlib and the [official commands](../../README.md#verification). The coordinator runs those checks separately. No Lean process was run for this review.

* F1 source `39492f2b9d9bf5e54b9a7a4d2d2ef849412696fb224f437dc33a2892ed0f5a4c`
* Finite power source `5ee070554f5da2603672310ff9d0363f19088ed2c74dc0f4571175c5941b031a`
* Original X1 source `3544ab04fcc2ea5cf0860822aeec10770691dce502c4c2762e7a584ec7fe37ca`
* Transform source `889f4f5217aaad585e1ac6ad44a67bce70a6df22101d689e24383fbc46ac89b5`
* Updated X1 source `9d3fb37a9efb8e465befbffc3c29d53845416f15dd4cf4de3bc8695d5bce1f1f`

Each linked declaration gives the complete Lean type including the definitions and section binders in its source at the indicated revision. For any individually cited theorem below the command is `bash scripts/verify.sh theorem Statement.MODULE MinimaxTesting.NAME` using the module suffix and qualified name in its row. F1 instead uses `bash scripts/verify.sh f1 Statement.Formal MinimaxTesting.mixtureProof`. The [F1 record](F1_formal_01.md#formal-verification) gives each component type. Follow the coordinator's [logs](../logs) for later replay results.

| Claim | Exact Lean type or source lines | Revision and module suffix | Name under `MinimaxTesting` | Official verification at audit time | Source reviewer |
| --- | --- | --- | --- | --- | --- |
| F1 | `MixtureTheorem.{u}` | `39492f2` Formal | [mixtureProof](../../Statement/Formal.lean#L13-L15) | Pending | refcheck |
| T1-B | [Nonnegative vector](../../Statement/PowerScalar.lean#L23-L29) | `5ee0705` PowerScalar | `Power.interpolation` | Pending | refcheck |
| T1-B | [Dimension factor](../../Statement/PowerScalar.lean#L77-L78) | `5ee0705` PowerScalar | `Power.dimension_factor` | Pending | refcheck |
| T1-B | [Margin](../../Statement/PowerScalar.lean#L88-L89) | `5ee0705` PowerScalar | `Power.success_margin` | Pending | refcheck |
| T1-B | [Integrated interpolation](../../Statement/PowerScalar.lean#L109-L115) | `5ee0705` PowerScalar | `Power.integral_interpolation` | Pending | refcheck |
| T1-B | [Fixed weights](../../Statement/PowerFinite.lean#L31-L37) | `5ee0705` PowerFinite | `Experiment.powerIntegral_bounds` | Pending | refcheck |
| T1-B | [Real orders](../../Statement/PowerFinite.lean#L64-L68) | `5ee0705` PowerFinite | `Experiment.powerConverse_bounds` | Pending | refcheck |
| T1-B | [Finite guarantee](../../Statement/PowerFinite.lean#L85-L94) | `5ee0705` PowerFinite | `Experiment.powerConverse_finite` | Pending | refcheck |
| T3-A | [Root convergence](../../Statement/PowerRoot.lean#L50-L52) | `889f4f5` PowerRoot | `Power.rootPoly_tendsto` | Pending | refcheck |
| T3-B | [Moments](../../Statement/PowerMoments.lean#L63-L66) | `889f4f5` PowerMoments | `Power.letterMoment_eq` | Pending | refcheck |
| T3-B | [Root expectation](../../Statement/PowerMoments.lean#L110-L114) | `889f4f5` PowerMoments | `Power.letterRoot_eq` | Pending | refcheck |
| T3-C | [Transform at any weights](../../Statement/PowerTransform.lean#L40-L41) | `889f4f5` PowerTransform | `Experiment.transformedPower_eq` | Pending | refcheck |
| T3-C | [Transform at optimized weights](../../Statement/PowerTransform.lean#L121-L122) | `889f4f5` PowerTransform | `Experiment.transformedConverse_eq` | Pending | refcheck |
| T3-C | [Finite comparison](../../Statement/PowerTransform.lean#L129-L137) | `889f4f5` PowerTransform | `Experiment.transformedConverse_bounds` | Pending | refcheck |
| X1 | [Extended exponent transfer](../../Statement/Exponents.lean#L16-L26) | `9d3fb37` Exponents | `Transfer.factor_two` | Pending | refcheck |
| X1 | [Legal row](../../Statement/Exponents.lean#L60-L67) | `9d3fb37` Exponents | `Transfer.row_bounds` | Pending | refcheck |
| X1 | [Sequences](../../Statement/Exponents.lean#L79-L84) | `9d3fb37` Exponents | `Transfer.tests` | Pending | refcheck |
| X1 | [Existence](../../Statement/Exponents.lean#L97-L99) | `9d3fb37` Exponents | `Transfer.row_exists` | Pending | refcheck |
| X1 | [Thresholds](../../Statement/Exponents.lean#L120-L129) | `9d3fb37` Exponents | `Transfer.row_finite` | Pending | refcheck |
| X1, T3-E | [Combined type](../../Statement/Exponents.lean#L134-L146) | `9d3fb37` Exponents | `Transfer.comparison` | Pending | refcheck |
| A2-G, A2-R, T3-D | No declaration asserted here | See [I3](I3_formal_02.md) for group witness work | — | Pending | Separate reviewer required for A2-G and A2-R |

## Outcome

**No unresolved mathematical objection to F1, the finite T1-B comparison, T3-A through C, the stated T3-D cost upper estimate or X1/T3-E at the recorded revisions.** The infinite expansion and its finite truncation miss the analytical size and practical cost goals. The finite threshold tests give separate sufficient and necessary conditions. They do not identify exact sample cutoffs. Neither exponent matching for the mixture's success nor a universal impossibility theorem follows.

Review status and formal certification are separate. The coordinator should attach the independent kernel logs and review [I3](I3_formal_02.md) with an auditor other than the authors of A2-G and I3. A2-R also remains a separate sketch. For further work see [the research avenues](../BOARD.md#research-avenues), in particular T2 and T4 for cost and E1/L1 for the rate sets.
