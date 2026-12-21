# Attempt record

[Board assignment](../BOARD.md#work-available) · [Research brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A18_order_01 / A18 |
| Agent and date claimed | order, 2026-12-21 |
| Starting revision | abf7ed4882228498e9df00eeefb5b42ecd4f1b11f65636d413cbc1b9d3b73adb |
| Exact question and method | Independently reconstruct and challenge the concrete estimator accuracy, all-orders finite sample tests and scale-free limits. Check the formal scope, literature and exact diagnostics. |
| Dependencies and their verification status | T27 da0f660, T30 b81fd23, T31 PilotDecay, PilotScreen, PilotLimits. |

## Claims and disposition

Independent mathematical and source review by order. The starting revision is the source snapshot. The coordinator published the assignment at `ed4099a` and the claim texts at `bb84776`. Every mathematical argument below has status **sketch** pending the required verification. No manuscript or independent kernel acceptance is implied.

| ID | Scope | Verdict |
| --- | --- | --- |
| A18-D | [T27-D/P](T27_coord_17.md), `da0f660`. The actual experiment's score, the optimizer event and its unconditional finite tape law | Accepted at the stated positive scale, for fixed replies and integer parameters. The quantified tree alone gives no efficient traversal theorem. |
| A18-O | [T30](T30_coord_18.md), `b81fd23`. Quantification over every order, including both exact equality cases | Accepted as an analytic characterization. A finite initial segment can give the wrong decision in either direction. |
| A18-S | [T31-S/L](T31_coord_19.md), `abf7ed4`. The threshold rule and extended limits | The Lean statements pass mathematical review. The original T31-L prose needs $m(n)\to\infty$ to assert agreement of **all** finite limits. The coordinator fixed the prose and added a separate `Pilot.screen` check in `dd40e7f`. |
| A18-C | Parameter and arithmetic counts, under the access assumptions below | Conditional estimates only. The exact grid tests and the pilot have different finite guarantees. |
| A18-R | Optional refinements of precision and order by elementary reductions | Outside all reviewed Lean types. |

## A18-D. A concrete score on the same good event

Fix a frozen experiment on any measurable space with $n\ge1$ and $M\ge2$. Write $r=e_n^\star$, $B_*$ for the fully optimized mixture, $\mu=M^{-1}\sum_i R_i$, $D$ for the sum of the unordered distinct-pair sample overlaps, and $T$ for the Fourier deficit of this experiment under $\mu$ at order $M+2$. No restriction on zero coordinates or singular pairs is needed. The benchmark keeps every simplex weight, both directions, every order and their original nesting.

Set $f(w)=1-J_{M+2}(w)$ where $J_p$ integrates the weighted sample likelihood $p$-norm. Then $T=\sup_w f(w)$. Write $A$ for the corrected proposal mass, $F$ for its normalized objective and $P=\sup_w F(w)$. The deterministic lemma assumes $A>0$, $D/2\le A\le2D$, $F\le1$, $0\le\eta$ with $440M^3\eta\le1$, and the pointwise error $|AF-f|\le10\eta D$. The simplex is nonempty. Taking suprema of the two pointwise inequalities gives $|AP-T|\le10\eta D$ without an assumption of optimizer attainment. For $P-6\eta\le z\le P+2\eta$ this implies
$$
 -22\eta D\le Az-T\le14\eta D.
$$
Subtracting $44\eta A$ makes the upper endpoint nonpositive relative to $T$, since $44A\ge22D$. The largest downward displacement is at most $(22+88)\eta D$. Clipping at zero is safe because $T\ge0$. Thus $y=\max(0,Az-44\eta A)$ satisfies
$$
 0\le y\le T,\qquad
 T-y\le110\eta D\le110\eta M^2 r
 \le \min\{220\eta M^2 T,r/(4M)\}.
$$
For the middle bound each binary sample overlap is at most $2r$ by restricting the universal rule to that pair. Summing gives $D\le M(M-1)r$. The final bounds use $T\ge r/2$ and the smallness condition. This is stronger in scope than `Approved`, whose witness could in principle be a different experiment sharing $n,M,r,B_*$. In [DirectScore](../../Statement/DirectScore.lean#L14-L30) the lower bound on $y$ is supplied by its definition in `direct_score`. The bare predicate `direct` contains four upper comparisons only.

**How the premises enter.** For a supplied distinct pair with one-letter overlap at least $2^{-b}$ the product of one-letter minima gives $D\ge2^{-bn}>0$. Here $b\in\mathbb N$. Use any integer $Q\ge440M^3$, $\eta=1/Q$, $J=nQ$, $\beta=J/(J+1)$, and levels $d$ and digits $s_c$ specified below. All ordered pairs have fixed code bijections and fixed replies at every prefix through $C=(d+2)^M$, exact at both endpoints, within $\delta_c=2^{-s_c}$ of the corresponding true one-letter CDF. The off-diagonal replies must also be in $\{0,1,\dots,2^{s_c}\}/2^{s_c}$. Neither monotonicity of the uncorrected replies nor agreement between different pair orderings is necessary.

Adding $2j\delta_c$ at prefix $j$ and dividing by $1+2C\delta_c$ ensures nonnegative increments and total one. For true atom mass $p_j$ the corrected mass differs by at most $4\delta_c+2C\delta_c\,p_j$. The sum of absolute deviations is at most $6C\delta_c$. Telescoping the product of $n$ corrected laws, weighting by a pair tilt bounded by $M^n$ and summing over at most $M^2$ pairs costs at most $6nCM^{n+2}\delta_c\le\eta D$. This applies to the mass and the normalized integrand in $[0,1]$. The common exact grid loses a factor bounded below by $\beta^n\ge1-\eta$ and an additive $M^{n+2}\beta^d\le\eta D$ by [the rounding estimates](../../Statement/ProposalError.lean#L27-L60). Hence the mass is between $(1-3\eta)D$ and $(1+\eta)D$ and the analogous uniform deficit error is within the looser $10\eta D$ used above. The decoder identity for every pair transfers the statements to the actual corrected proposal. The product law here only justifies the comparison.

[DirectRisk](../../Statement/DirectRisk.lean#L12-L51) fixes a draw functional agreeing on **every** real test with the normalized finite proposal. Its gain map is globally nonnegative, bounded by $M/\eta$ on nonnegative data, and within $\eta$ coordinatewise of the pulled smoothed gain there. The [verified online theorem](../manuscripts/optimizer.md) applies when $N>0$ and $\log M\le N\eta^3/M$. Its two centered bounded sums have combined second moment at most $2N$, so the bad interval probability is at most $2/(N\eta^2)$. The accumulated cost is divided by $N$ once. Membership in this one interval gives `good` and the actual score estimate together. There is no extra union bound for the latter assertion. The specialized sampler supplies the proposal law and a positive mass. The budget uses the rounded gains and $N=M^2Q^3+2KQ^2$, hence the step condition by $\log M\le M$ and failure at most $1/K$.

The capped algorithm makes at most $H=N(2n+2)$ categorical calls. At each reached positive integer row, the least sufficient width gives acceptance greater than one half or exactly one, including a width-zero deterministic row. $R=\ell(KH)$ independent attempts, with $\ell$ the binary length, give rejection probability at most $2^{-R}$. The lost mass is at most $H2^{-R}\le1/K$ by summing conditional losses. The capped sublaw on accepted paths is dominated by the ideal law. This comparison avoids any independence assumption between acceptance and the output. In [the report definition](../../Statement/OutputReport.lean#L39-L50) a missing output is bad. Therefore the $2/K$ bound concerns all tapes and is only informative for $K>2$. The tree reports the accumulated real cost, with $y$ obtained by the displayed scaling and clipping. Detecting a successful accuracy event from a returned number alone is unavailable. For relative score tolerance $\zeta>0$ one may also impose $Q\ge220M^2/\zeta$. This controls $T-y$ relative to $T$ and leaves the finite-order gap $r-T$ in place. If all overlaps vanish, [C1](C1_cert_01.md) gives $r=T=0$. That case is outside `accurate_tree`.

## A18-O. The order limit and exact finite tests

For each integer $k\ge0$, let $p=k+2$, $a_k=1-1/p$ and $T_k=1-\inf_w J_p(w)$. The fixed-order identity [OrderFourier](../../Statement/OrderFourier.lean#L17-L25) uses a one-draw log vector with coordinates $\log(f_i+\rho)$, $f_i=(dR_i/d\mu)_{\rm real}$ and $\rho=(1+|d_0|)^{-1}$ for a free real $d_0$. A smooth cutoff equal to one on $\|z\|^2\le h-1$ and zero on $\|z\|^2\ge h$ multiplies $\|(w_i e^{z_i})_i\|_p$. The kernel is smooth even for weights with zeros because some weight is positive. Its compact support gives an integrable Fourier transform. Fourier inversion and Fubini against a probability law are valid by absolute domination by that transform. Independence raises the one-letter characteristic function to the $n$th power.

For fixed $d_0$, the integral of the cutoff score is bounded by the uncut perturbed integral. Along $h\to+\infty$ the cutoff becomes one pointwise. A single integrable majorant for all perturbations and cutoffs is $\sum_i w_i\prod_j(f_i(x_j)+1)$, with integral at most $2^n$. Thus the supremum over $h$ is the uncut perturbed value. This value is at least $J_p(w)$ by monotonicity for nonnegative inputs. Along $d_0\to+\infty$ it converges down to $J_p(w)$ by domination. Taking the infimum in that order gives `orderScore_eq`, with no max-min interchange. The transform identity itself makes sense for every probability $\mu$ by using the prescribed versions of the derivatives. Domination of each law by $\mu$ enters the risk comparison.

For weighted sample likelihoods $v$ and $m=\max_i v_i$, pointwise
$$
 m\le\|v\|_p\le \min\{M^{1/p}m,\ m^{a_k}\|v\|_1^{1/p}\}.
$$
Integrate, use Hölder and $\int\|v\|_1=1$. The lower bound applies at every weight and the upper bounds at the minimizer of the maximum integral from F1. Consequently
$$
 1-r\le1-T_k\le\min\{M^{1/p}(1-r),(1-r)^{a_k}\}
 \le 1-a_k r.
$$
The final inequality uses weighted AM–GM with $1-r$ and 1. The resulting $0\le r-T_k\le r/p$ is uniform in the experiment and both size parameters. Taking limits gives $\sup_k T_k=r$. The first criterion $r\le\varepsilon$ is equivalent to $T_k\le\varepsilon$ for all $k$. The second $r\ge1-\varepsilon$ is equivalent to $T_k\ge a_k(1-\varepsilon)$ for all $k$, since $a_k\ge0$ and $a_k\to1$. These include equality and all real $\varepsilon$. At any fixed order one obtains sufficient and necessary thresholds $a_k\varepsilon,\varepsilon$ for the first test and $1-\varepsilon,a_k(1-\varepsilon)$ for the second when $0<\varepsilon<1$. Each separation is the relevant threshold divided by $p$. Apply the exact predicates on valid cells of either grid. The first qualifying size is the minimum of that set when nonempty. For a permanent guarantee take the minimum of the valid sizes all of whose later valid sizes qualify, if any. Either set may be empty. There is no monotonicity premise or guaranteed bound on sample-index separation.

**Finite-prefix challenge.** For $n=1$, two laws with common atom probability $c$ and otherwise private observations give $r=c/2$ and $T_k=c(1-2^{1/p}/2)$. The common atom requires an equiprobable guess to minimize the worst error. Convexity and symmetry minimize the norm at equal weights. For every finite integer $L\ge2$ these examples defeat both replacements of “every $k$” by $2\le p\le L$.

* With $c=1$, take $\varepsilon=1/2-1/(8L)$. All tested deficits satisfy $T_k\le\varepsilon$ since $2^{1/p}\ge1+(\log 2)/p$ and $\log 2>1/4$. Yet $r>\varepsilon$.
* With $c=1/2$, take $1-\varepsilon=1/4+1/(32L)$. By the secant inequality for $2^u$ on $[0,1/2]$, $T_k-a_k r=(1+1/p-2^{1/p})/4\ge(3-2\sqrt 2)/(4p)>1/(32p)$. All tested lower comparisons pass, yet $r<1-\varepsilon$.

This challenges only truncation of these predicates. A different method may use a finite amount of additional information. At $c>0$ every finite order has $T_k<r$, so treating one finite order as an exact risk also mishandles equality.

## A18-S. The pilot and asymptotics

Let $s\in\mathbb N$, $b=\ell(4M)+n^2+s$ and $\delta=2^{-b}$. Write $d_{ij}$ for the one-draw overlap. Suppose the fixed real off-diagonal replies $v_{ij}$ satisfy $|v_{ij}-d_{ij}|\le\delta$. At $v_{ij}>2\delta$ one obtains $d_{ij}>\delta$, sufficient for the positive branch. Equality belongs to the quiet side. If every reply is at most $2\delta$, then each $d_{ij}\le3\delta$. To see the required risk estimate directly, apply maximum likelihood on the first observation, selecting the least maximizing index. Under label $i$, a selection of $j\ne i$ implies $f_i\le f_j$, so that part of the error is at most $\int\min(f_i,f_j)$. Summing gives
$$
 r\le3(M-1)\delta<4M\delta\le 2^{-n^2-s}.
$$
For $2^{-s}\le\min(\varepsilon,1-\varepsilon)$ this implies both $r\le\varepsilon$ and $r<1-\varepsilon$. With $s=0$ there is no positive tolerance satisfying that premise. The superexponential estimate still holds. A quiet answer can occur at positive risk, e.g. the preceding two-label case with $c=\delta$ and exact replies. Therefore returning zero loses finite square-root accuracy and any positive lower relative guarantee there.

`Screened` requires some `Approved` witness $x$ with $y=x$ or $y=0$ and $r\le2^{-n^2}$. The actual analytic $T$ is an admissible witness on quiet cells. The evaluator never needs to calculate that witness. On positive cells T27 supplies an approved output on its good event. Any changed value has $0\le x\le r\le2^{-n^2}$. To check both exponent limits independently, truncate the two extended error exponents at any finite height $C>0$. Whenever a change occurs at sufficiently large $n$, the old exponent is at least $n\log2>C$ or infinite, while the new exponent is infinite. The truncated exponents thus agree eventually for every $C$. Truncation commutes with both lower and upper limits on $[0,+\infty]$. Letting $C$ increase gives the two exact equalities including alternating zeros. For success, $1-x\le1-y\le2(1-x)$ since $2^{-n^2}\le1/2$ on valid cells. Also $|x-y|\le2^{-n^2}\to0$. Combine with [the approved path theorem](../../Statement/AllCellsTests.lean#L81-L112).

**Objection and correction.** At `bb84776` the T31-L prose said every eventually valid sequence. Take $M=2$ and identical laws for every $n$. Then $x=y=T=1-2^{-3/4}$ is approved, whereas $r=1/2$. Their interior limits disagree. [`screened_path`](../../Statement/PilotLimits.lean#L13-L16) explicitly assumes $m(n)\to\infty$. The coordinator corrected T31-L and added the separate `screen` verification entry in `dd40e7f`. I checked those revisions. The objection is resolved.

The path theorem assumes eventual screening on one path. The grid theorem assumes one cutoff in $n$ working for **every** $M\ge2$, with a fixed array of experiments across rates. It then handles every $\gamma>0$ and both size laws simultaneously. Neither theorem constructs a random coupling. Given a common probability space and the stated marginal failure probabilities with $K=2Ln(n+1)M(M+1)$ for a positive integer $L$, the [T22 argument](T22_allcells_01.md) gives failure somewhere at $n\ge d,M\ge e$ of probability at most $1/(Lde)$ for $d\ge1,e\ge2$. This follows by summing two telescoping series and uses no cross-cell independence. It yields a simultaneous finite event of probability at least $1-1/(2L)$ and the eventual screening premise almost surely. Coupling, fixed valid oracle replies, and the per-cell failure implication have to be supplied separately.

## Four tests

Write $h(t)=1-\sqrt{1-t}$. The exact order supremum is $r$ on each cell. In the numerical columns use T27 only on its good event with a positive witness or a separate exact zero certificate. For asymptotics use eventual good cells, or eventual screening as appropriate.

| Test | Full frozen mixture by [F1](F1_formal_01.md) and [I3](I3_formal_02.md) | T27 and T31 |
| --- | --- | --- |
| Finite | $h(r)\le B_*\le r$ | For T27, $h(r)\le y\le T\le r$ and $h(B_*)\le y\le1-(1-B_*)^2$. Quiet T31 returns a lower bound with an additive certificate, but fails the lower accuracy inequality at positive risk. |
| Exponential error exponent | Both lower and upper limits agree with $r$ | Both limits agree with $r$, even with zeros. |
| Linear error exponent | Both limits agree with $r$ | Both limits agree with $r$, even with zeros. |
| Exponential success exponent | A factor of two can be lost | Both limits agree with $1-r$, including through the mixture gap. |
| Linear success exponent | Both limits vanish by the $1/M$ floor | Both limits vanish. |
| Exponential rate sets | Both endpoint sets agree with those of $r$ | Both endpoints and every real limiting value agree with $r$, including boundaries. |
| Linear rate sets | Both endpoint sets agree with those of $r$ | Both endpoints and every real limiting value agree with $r$, including boundaries. |

The approved comparison gives $y\ge(1-1/(M+2)-1/(4M))r$ and $1-y\le(9/4)(1-r)$ by the [finite bounds](../../Statement/AllCellsTests.lean#L33-L54). This explains why $M\to\infty$ recovers every ordinary limit and constants suffice for both exponent comparisons. The statements preserve arbitrary rate sets without asserting thresholds or intervals.

## A18-C. Computational scope

The exact order expression has $M$ simplex coordinates, $M$ inequalities and one normalization equation, two free real scalars and one unbounded integer $k$. There is one parameterized one-draw characteristic integral, two $M$-dimensional Euclidean integrals, and $O(M)$ elementary summands per integrand. The mean law can itself be formed from the $M$ laws. Formally $n$ enters as a power, with $O(\log(n+1))$ multiplications by repeated squaring for a single characteristic value. For $x=\lceil e^{n\gamma}\rceil$ or $l=\lceil n\gamma\rceil$ the dimensions and displayed summand counts scale as $O(x)$ or $O(l)$ respectively. Continuous optimization, arbitrary precision integration and the unbounded order predicate carry no finite uniform evaluation guarantee. The mathematical truncation error is at most $1/p$, sufficient for absolute error $\tau$ at $p\ge1/\tau$ before any numerical error. An absolute tolerance alone need not resolve a tiny risk. Computing the supremum by secretly evaluating the original product-space dual would violate the brief.

For the positive branch let $\ell$ denote binary length for positive integers. The budgets taken from [SamplingBits](../../Statement/SamplingBits.lean), [DirectBudget](../../Statement/DirectBudget.lean) and [CountsBits](../../Statement/CountsBits.lean) are
$$
\begin{aligned}
 E_0&=\ell(Q)+(n+2)\ell(M)+bn,\qquad d=nQE_0,\qquad
 s_c=\ell(6n)+M\ell(d+2)+E_0,\\
 N&=M^2Q^3+2KQ^2,\qquad H=N(2n+2),\qquad R=\ell(KH),\\
 B&=1+n(s_c+2+M\ell(d+2))+nd\,\ell(nQ+1)+(n+2)\ell(M).
\end{aligned}
$$
The count $HBR$ concerns bits on one trajectory. Materializing the uniform tape law would involve $2^{HBR}$ entries. Even a single whole-code row has $C=(d+2)^M$ slots. An arbitrary code bijection can be expensive. The existence of a tree realizing the output law with an upper bit bound does not give its preparation or lookup time.

For a conditional estimate choose an order with the two pair digits most significant and the remaining digits in a fixed radix order. Use a deterministic oracle returning the above dyadic one-letter CDF values on demand with fixed answers. This requires access to the joint vector of one-letter densities under the mean, including the specified convention at each threshold. Using separate component integrals incurs up to an additional factor $M$ and a rounding budget. The cost of integrating arbitrary laws or deciding threshold ties is separate. The pilot can be streamed with $M(M-1)$ queries, $O(M^2 b)$ comparison work and $O(b+\log M)$ bits of memory if answers are supplied in fixed point. The `screen` hypothesis itself permits arbitrary real replies within the error interval.

For clarity, one possible accounting outside these types parallels [A16-C](A16_execution_01.md#a16-c-cost-and-limits-of-the-construction). Put $a=d+1$, $S=nd+1$, $I=1+M\ell(d+2)$. The $a^2$ possible retained digit pairs occupy known intervals per pair. Their corrected masses use two endpoints apiece. The forward updates for each pair examine at most $a^2$ predecessors per state per stage with at most $S^2$ states. Cache the tables and grid powers. Each iteration can scan $M^2$ pair weights, $S^2$ terminal entries, and $n$ transition rows of $a^2$ entries. Bisection for the full letter then needs $O(I)$ CDF calls per retained letter. This gives $O(M^2a^2+NnI)$ prefix queries, separate from pilot calls. A conservative number of arithmetic operations, treating all operands as integers of adequate size, is
$$
 U=O\big(M^2(n+1)S^2a^2+
 N[M^2+S^2+n(a^2+I+M+R)+M^2\ell(MQ^2)\ell(M+2)]\big).
$$
Here powered gain comparisons avoid real roots and can use bisection over $0,\ldots,MQ^2$. The pulled gain has denominator dividing $MQ^2$, the update multiplier has denominator dividing $M^2 Q^4$ and is at most two. With integer unnormalized weights, each step therefore adds $O(u)$ bits per weight for $u=\ell(2M^2Q^4)$. Summing costs over all stages using products of their denominators takes $O(N^2u)$ bits. The powered comparisons require degree $O((M+2)^2)$ in the rational inputs. A conservative bit length is
$$
 Z=O\big((M+2)^2[B+\ell(K)+\ell(N)+Nu]+N^2u\big).
$$
With indexed arrays and schoolbook arithmetic, $O(U Z^2)$ bit work and $O(Z[M^2(n+1)S^2+M+I])$ bits of storage suffice for this schedule excluding law-oracle work, with bits generated on demand. Keeping the entire tape costs another $HBR$ bits. These counts are a sketch for a specific schedule, independent of the existence claim in T27. The dedicated [T28](T28_interval_01.md), [T29](T29_table_01.md), [T32](T32_table_02.md) and [T33](T33_coord_20.md) work needs its own review.

For example fix $L\ge1,s\ge0$, set $K=2Ln(n+1)M(M+1)$, $Q=440M^3$, and use the pilot value of $b$. These are upper budgets when a positive branch is needed. The estimates use $M=\Theta(e^{n\gamma})$ and $M=\Theta(n)$, with fixed $\gamma>0$.

| Quantity | Exponential grid | Linear grid |
| --- | --- | --- |
| Pilot queries and bits per answer | $O(x^2)$ and $\Theta(n^2)$ | $O(n^2)$ and $\Theta(n^2)$ |
| Levels $d$ and prefix precision $s_c$ | $\Theta(n^4x^3)$ and $\Theta(n^3+nx)$ | $\Theta(n^7)$ and $\Theta(n^3)$ |
| Optimizer steps $N$ | $\Theta(x^{11})$ | $\Theta(n^{11})$ |
| Prefix queries for the ordered schedule | $O(n^8x^8+n^2x^{12})$ | $O(n^{16})$ |
| Tape cap $HBR$ | $\Theta(n^8 x^{14})$ | $\Theta(n^{20}\log^2 n)$ |
| Conditional time and space outside the oracle | $\exp(O_\gamma(n))$ | Polynomial in $n$ |

For independent T27 input $b$ without the pilot, the cost depends on that parameter and no bound on it follows from the fixed experiment assumptions. Greater precision in $T$ uses $Q=\max(440M^3,\lceil220M^2/\zeta\rceil)$, giving polynomial dependence on $1/\zeta$ and $K$, potentially exponential dependence on their bit lengths.

## Primary literature

* [Routtenberg and Tabrikian, (21), p. 6](https://arxiv.org/pdf/1005.2880#page=6), [(27)–(28), pp. 7–8](https://arxiv.org/pdf/1005.2880#page=7), and [(33), p. 9](https://arxiv.org/pdf/1005.2880#page=9) contain the fixed-prior deficit, its MAP limit, and the dimension factor. Set their parameter to $p/(p-1)$ with our $p=k+2$. Multiplying the posterior norm by the mixture density cancels the normalization wherever positive. All weighted terms vanish on the zero-density region. Their detector restriction in Section II-B permits MAP. These fixed-prior formulas have exact antecedents. The minimax comparison additionally takes the dual optimum over every weight.
* [Sason and Verdú, (165) and Theorem 11, (166)–(167), p. 21](https://arxiv.org/pdf/1701.01974#page=21), and [Remarks 28–29, (176)–(178)](https://arxiv.org/pdf/1701.01974#page=22) give fixed-prior entropy bounds, a sharper piecewise interpolation and its infinite-order limit. The inequality used in A18-O follows directly from the weaker interpolation and F1. The relative constant in T30 need not be optimal.
* [Eberlein, Glau and Papapantoleon, Remarks 3.1, 3.3 and Theorem 3.2, (3.3), pp. 10–11](https://arxiv.org/pdf/0809.3405#page=11) provide a related expectation transform in a pricing setting. With zero damping and shift and frequency rescaled by $2\pi$, the relevant variant is (A1′), putting Fourier integrability on the test function. The direct inversion argument here allows atoms and does not use their model assumptions.
* [Cesa-Bianchi, Mansour and Stoltz, Section 3, Lemma 2, pp. 8–9](https://arxiv.org/pdf/math/0602629#page=8) give the Prod regret estimate underlying the optimizer. For gains $g\in[0,M/\eta]$ the quadratic correction obeys $(\eta^2/M)g^2\le\eta g$. The uniform shift, positive scale and capped-tape statement are additional steps.
* [Bhattacharyya et al., (1), Theorem 5 and Definition 7, pp. 1, 4–5](https://arxiv.org/pdf/2502.10527#page=4) give the binary statistical similarity setting and a deterministic relative approximation for explicitly represented product distributions. Their scalar ratio compression differs from the joint density CDF access in A18-D. [Yasaei Sekeh, Oselio and Hero, (8)–(9), p. 3](https://arxiv.org/pdf/1811.06419#page=3) state the pairwise Bayes comparison, also [Wisler et al., (5), p. 2595](https://dihana.cps.unizar.es/proceedings/ICASSP/2016/pdfs/0002594.pdf#page=2). The one-draw maximum likelihood proof above establishes the required worst-case upper bound without prescribing a prior.

The joint numerical guarantee and its use with a superexponential cutoff for all growing paths appear specific to this project relative to these references. I make no priority claim.

## A18-R. Optional reductions outside the reviewed statements

**Smaller pilot budget.** Write $A_{ij}$ for the one-draw Bhattacharyya affinity. Cauchy–Schwarz on the square roots of $\min(f_i,f_j)$ and $\max(f_i,f_j)$ gives $A_{ij}^2\le d_{ij}(2-d_{ij})\le2d_{ij}$. The [affinity comparison](../../Statement/CertificateAffinity.lean#L106-L110) gives $r\le(M-1)\max_{i\ne j}A_{ij}^n$. Take $b=3+2(n+s+\ell(M))$ and the same two-radius test. Quiet replies now imply $A_{ij}\le\sqrt{6\cdot 2^{-b}}<2^{-(n+s)}/M$, so $r<2^{-n^2-s}$ still holds with only $O(n+s+\log M)$ pilot bits. The positive branch still certifies $d_{ij}\ge2^{-b}$. This variation would require a new formal screening lemma.

**Changing the numerical order.** T30 varies the analytic order without changing the laws. T27 is tied to the label count. A way to apply T27 with order $m+2$ for arbitrary integers $m\ge M$ is to enlarge the observation space by $m-M$ disjoint new points and give one to each added label as a private deterministic observation. As $n\ge1$, the added labels are perfectly classified. Restricting any rule to old samples and reallocating all added-label probabilities to one old label cannot increase the old errors. Extending any old rule on old samples and classifying private observations exactly gives the other inequality. The optimum risk remains $r$.

For old total simplex mass $u$, the enlarged integrated norm equals $u J_{m+2}(w)+(1-u)$ with $w$ the normalized old weights, arbitrary if $u=0$. Indeed the new mean gives the old component mass $M/m$ and each added atom mass $1/m$. On old samples the likelihood rescaling $(m/M)^n$ cancels that of the reference law. On mixed samples every product density vanishes. The enlarged deficit optimum therefore equals $T_m$ of the original experiment since the old optimum is nonnegative. With the same original positive pair and the larger budget, T27 implies
$$
 0\le r-y\le \left(1/(m+2)+1/(4m)\right)r\le5r/(4m).
$$
For desired relative tolerance $\tau>0$ on risk take $m\ge\max\{M,5/(4\tau)\}$. For both risk and success take $m\ge\max\{M,5M/(4\tau)\}$ using $1-r\ge1/M$. This is a probabilistic numerical guarantee on the good event. It gives no finite equality decision.

One-letter access can be reduced to the original CDF oracle if arbitrary radix orders and the new resolution are available. For old observations the digit thresholds and densities rescale by the same factor $m/M$, while added coordinates are zero. Old tuples thus occupy an ordered subsequence of the enlarged radix list, with inherited digit priority. Compute the number below a given prefix by binary search over old tuple ranks and insert the added zeros when comparing ranks. A single old CDF evaluation there, scaled by $M/m$, plus the explicitly counted private contributions gives the new probability. Request one extra bit of old accuracy, round the result to the nearest new dyadic and set both endpoints exactly. The triangle inequality gives the required tolerance. Rank arithmetic and counting the private terms are polynomial in $m$ and the digit bit length. No reduction to a fixed old order is assumed. A simultaneous union over orders can use another summable confidence allocation. The cost estimate in A18-C would use $m$ in place of $M$ and the adjusted confidence budget. Formalization of the enlargement and oracle simulation remains open.

## Independent exact diagnostics

I ran the following as `python3 -` with Python 3.14.10 and exit status 0. It uses integer powers and rational comparisons, without quadrature or a sampling approximation. The synthetic endpoint perturbations test the transfer inequalities. Their realizability as optimizer trajectories is outside this diagnostic. For a common symbol of probability $t$ and private symbols otherwise, only the all-common observation is ambiguous. With $u=t^n$, symmetry yields $r=u(1-1/M)$ and $T=u(1-M^{1/p}/M)$. The direct check uses $F=(f+\sigma 10D/Q)/A$ with the supremum shifted by $e/Q$ to form $z$. The prefix check includes a later failing order in both examples. The pilot check varies both true overlaps and signed reply errors, including threshold ties. The budget check recomputes the cap for $L=1,n=1,M=2,b=0$. The last check concerns the combinatorics of the optional CDF reduction.

```python
from fractions import Fraction as F
from math import comb
from itertools import product

# Direct transfer at the corners of the allowed numerical errors.
cases = 0
for M,qf,n,t in product((2,3,5,9), (1,4), (1,3), (F(1,8),F(1))):
    p = M+2
    Q = qf*440*M**3
    u = t**n
    D,r = comb(M,2)*u, u*F(M-1,M)
    # T = u*(1 - M**(1/p)/M), so T >= h iff ge(h).
    def ge(h):
        return (1-h/u)*M >= 0 and ((1-h/u)*M)**p >= M
    for A,s,e in product((D/2,D,2*D),(-1,1),(-6,2)):
        # F(w)=(f(w)+s*10*D/Q)/A where sup f=T, z=sup F + e/Q
        cap=A-s*10*D/Q
        assert cap >= u or ((1-cap/u)*M)**p <= M
        gap = ((44-e)*A-s*10*D)/Q
        assert 0 <= gap <= 110*D/Q and ge(gap)
        assert gap <= 110*M**2*r/Q and ge(gap*Q/(220*M**2))
        assert gap <= r/(4*M)
        if (A,s,e)==(2*D,-1,-6):
            assert gap == 110*D/Q
        cases += 1
print("direct",cases)

# Binary common symbol experiment, n=1. T=c*(1-2**(1/p)/2).
tests = 0
for L in (2,5,11,23,64):
    limit = F(1,2)-F(1,8*L)
    threshold = F(1,4)+F(1,32*L)
    for p in range(2,L+1):
        a=F(p-1,p)
        assert (2*(1-limit))**p <= 2 and limit < F(1,2)
        assert (2*(1-2*a*threshold))**p >= 2 and threshold > F(1,4)
        for c in (F(1),F(1,2)):
            assert (2*(1-a*c/2/c))**p >= 2 > (2*(1-c/2/c))**p
        tests += 1
    p=16*L
    assert (2*(1-limit))**p > 2
    assert (2*(1-2*F(p-1,p)*threshold))**p < 2
print("prefixes",tests)

quiet=loud=lost=0
for n,M,s in product(range(1,9),(2,3,7,32),(0,1,7)):
    b=(4*M).bit_length()+n*n+s
    delta=F(1,2**b)
    for c in (F(0),delta,2*delta,3*delta,4*delta,F(1)):
        r=c**n*F(M-1,M)
        for j in (-1,0,1):
            reply=max(0,min(1,c+j*delta))
            if reply <= 2*delta:
                assert r < 3*M*delta < F(1,2**(n*n+s))
                quiet += 1
                lost += int(r>0)
            else:
                assert c>delta and c**n>=F(1,2**(b*n))
                loud += 1
print("quiet, loud, positive quiet",quiet,loud,lost)

n,M,b,K,Q=1,2,0,24,3520
J=n*Q
ell=Q.bit_length()+M.bit_length()*(n+2)+b*n
d=J*ell
s=(6*n).bit_length()+(d+2).bit_length()*M+ell
B=1+(s+2+(d+2).bit_length()*M)*n+(J+1).bit_length()*n*d+M.bit_length()*(n+2)
N=M*M*Q**3+2*K*Q**2
H=N*(2*n+2)
R=(K*H).bit_length()
assert F(2*Q*Q,N)+F(H,2**R)<=F(2,K)
print("d,s,B,N,R,HBR",d,s,B,N,R,H*B*R)

# Restriction of padded lexicographic CDF queries to the old law.
from bisect import bisect_left
base,M,m = 3,2,4
padded = [(i,j,0,0) for i,j in product(range(base),repeat=2)]
private = [(0,0,1,0),(0,0,0,1)]
checked = 0
for i,j in product(range(m),repeat=2):
    if i==j:
        continue
    order = [i,j]+[k for k in range(m) if k!=i and k!=j]
    def rank(a):
        return sum(a[k]*base**(m-1-e) for e,k in enumerate(order))
    old=sorted(map(rank,padded))
    new=list(map(rank,private))
    # An arbitrary law on old code ranks.
    w=[F((k+1),sum(range(1,len(old)+1))) for k in range(len(old))]
    mixed = [(r0,F(M,m)*v) for r0,v in zip(old,w)]+[(r0,F(1,m)) for r0 in new]
    for k in range(base**m+1):
        prefix=sum(w[:bisect_left(old,k)])
        direct=sum(v for r0,v in mixed if r0<k)
        assert F(M*prefix+sum(r0<k for r0 in new),m) == direct
        checked += 1
print("restricted prefixes",checked)
```

```text
direct 384
prefixes 100
quiet, loud, positive quiet 864 864 576
d,s,B,N,R,HBR 63360 53 760414 175051571200 44 23427653121395916800
restricted prefixes 984
```

## Source and verification map

Each link identifies the exact Lean type, including section variables in the linked module. Use [the pinned environment](../ENVIRONMENT.md) with Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. At the indicated revision the command for each row is `bash scripts/verify.sh theorem Statement.X MinimaxTesting.Y`, substituting the module and name. I did not run Lean or either replay. The transitive axiom report, two kernel verdicts, logs, exit status and clean repeat for each new target remain with the coordinator. An audited combined theorem may cover multiple entries if its exact conclusion and dependency graph cover those claims.

| Claim | Revision | X and source of type | Y |
| --- | --- | --- | --- |
| A18-D | `da0f660` | [DirectScore](../../Statement/DirectScore.lean#L19-L29) | `Experiment.direct_score` |
| A18-D | `da0f660` | [DirectRisk](../../Statement/DirectRisk.lean#L15-L33) | `Prefix.precise_risk` |
| A18-D | `da0f660` | [DirectRisk](../../Statement/DirectRisk.lean#L57-L76) | `Prefix.precise_sampler` |
| A18-D | `da0f660` | [DirectBudget](../../Statement/DirectBudget.lean#L19-L52) | `Cap.accurate_tree` |
| A18-O | `b81fd23` | [OrderFourier](../../Statement/OrderFourier.lean#L112-L113) | `Experiment.orderScore_eq` |
| A18-O | `b81fd23` | [OrderFourier](../../Statement/OrderFourier.lean#L150-L152) | `Experiment.orderConverse_eq` |
| A18-O | `b81fd23` | [OrderTests](../../Statement/OrderTests.lean#L18-L23) | `Experiment.order_bounds` |
| A18-O | `b81fd23` | [OrderTests](../../Statement/OrderTests.lean#L43-L53) | `Experiment.order_tests` |
| A18-S | `abf7ed4` | [PilotDecay](../../Statement/PilotDecay.lean#L28-L30) | `Pilot.small_matching` |
| A18-S | `abf7ed4` | [PilotScreen](../../Statement/PilotScreen.lean#L43-L52) | `Pilot.screen` |
| A18-S | `abf7ed4` | [PilotLimits](../../Statement/PilotLimits.lean#L13-L16) | `Pilot.screened_path` |
| A18-S | `abf7ed4` | [PilotLimits](../../Statement/PilotLimits.lean#L57-L59) | `Pilot.screened_grids` |

## Handover

On 2026-12-21 I read the source snapshots, reconstructed the three arguments, checked the claim records and reviewed the corrected T31 text at `dd40e7f`. No unresolved mathematical objection to the corrected T27, T30 and T31 claims. The coordinator should cover positive-branch accuracy, both exact tests, the actual pilot threshold lemma and the conditional grid theorem in the replay plan. The [board](../BOARD.md#research-avenues) tracks implementation, replays and validation separately. A18-C and A18-R are unverified sketches. No general impossibility result, deterministic polynomial algorithm, or uniform finite accuracy without scale information follows from this review.
