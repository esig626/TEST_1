# A1 independent mathematical and scope audit

See the [shared board](../BOARD.md).

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A1_audit_01, independent reviews of T1, I1, I2, and the realization and transfer declarations |
| Agent and date claimed | audit, 2026-12-21 |
| Starting revision | 6f558f693fc85bba17ded4282bea2e0b92356cf9d6df9dcb01b7e2649d99ec58 |
| Exact question and method | Independently derive and challenge the arguments, match scope and costs, compare with primary sources, replicate relevant computations, and inspect the exact types of Realization and Transfer at the coordinator’s recorded revision. |
| Dependencies and their verification status | Frozen Statement.lean and reference argument. F1 and research sketches unverified. Coordinator owns Lean checks, axiom audits and kernel replays. |

## Claims

Claim published at `48f6b8d`. I checked [T1](T1_construct_01.md) and [I1](I1_obstruction_01.md) at `6918624` and [I2](I2_obstruction_02.md) at `6f558f6`. I also reviewed the revisions and exact statements specified below. Every mathematical assertion made here has status `sketch` under the brief, including disproofs and proposed repairs. The checks do not confer formal verification.

Fix one arbitrary table of the frozen experiments, indexed by integers $n\ge1,M\ge2$, before varying $\gamma>0$. Write $E=e_n^\star$, $S=1-E$, and $B$ for the original full mixture. The same table is used for both $M=\lceil e^{n\gamma}\rceil$ and $M=\lceil n\gamma\rceil$ on valid indices. The cost and input restrictions differ among the attempts. In particular, access to finitely many exact numbers does not include access to a function on an uncountable domain.

| Claim ID | Scope and assertion | Label | Dependencies |
| --- | --- | --- | --- |
| A1.T | T1-A,B,D,E,F for arbitrary frozen experiments. The power comparison passes all four mathematical tests, subject to the duality and integral steps below. The precision cost uses the corrected tolerance convention at `a0bfb55`. | sketch | F1 dual, F1 accuracy for direct comparisons to $B$, Fourier inversion, stated bin oracle |
| A1.M | T1-C and I1.1 agree. The exact private-mass solution and block witness distinguish $S$ from $1-B$ at exponential scale. T1-C2 at `a0bfb55` attains equality for all $M\ge9$ and $n\ge1$. | sketch | Frozen definitions only |
| A1.K | I1.2 rules out the stated fixed-arity summaries in tests 1, 4 and the two exponential exponents. | sketch | Equivalence separately for each restriction |
| A1.Q | I1.3 and I1.4 exclude the specified deterministic scalar algorithms. On the binary witness the upper algorithm works with nonnegative tail estimates. Signed lower estimates alone can violate validity. | sketch | Local integrands and no other access. Product-coordinate simulation or atomless purification |
| A1.C | I2.1–I2.3 give the stated finite partial comparison, exponent interval and scalar implementation. | sketch | Pair overlap inequalities, specified scalar oracle for I2.3 |
| A1.R | At `c815492` the realization theorems cover all cells and simultaneous path limits of one family on $\mathbb N$. The transfer theorems give implications conditional on scalar accuracy. | sketch | Frozen risk and FormalRules for realization. No F1 assumption for either group |

## Attempt history

| Date and revision | Challenge | Outcome |
| --- | --- | --- |
| 2026-12-21, `6918624` and `6f558f6` | Optimize the witness independently, test singular endpoints and compare retained information. | No contradiction between T1 and I1. A signed-tail implementation fails. Normalize dyadic input length in T1-E and I1.4. |
| 2026-12-21, `c815492` and `5ee0705` | Compare the source types with the claims and frozen definitions. | Scopes match the finite and limiting statements specified below. No kernel run by this auditor. |
| 2026-12-21, `a0bfb55` | Recheck T1-E correction and the stronger saturation example T1-C2. | Tolerance representation issue resolved. Uniform weights at order two give the reverse inequality directly. |

## Independent derivation and attempted disproof

### A1.M — optimization over the entire mixture

The shared outcome of mass $1-\rho$ and otherwise private supports give $S=\rho+(1-\rho)/M$ by averaging the decision at that outcome and guessing uniformly there. This is achieved by taking the single-observation blank probability $(1-\rho)^{1/n}$. For a different route to the optimized constraint, let $a=\lambda-1>0$, $z=1-\varepsilon$, and $y=-a\log w_i$ for $0<w_i<1$. The log moment is $L(y)=\log(1-\rho+\rho e^y)$. Its tangent of slope $\beta\in(\rho,1)$ touches at
$y_*=\log(\beta(1-\rho)/(\rho(1-\beta)))$ and has intercept $-D(\beta\Vert\rho)$. Existence and uniqueness of the solution of $D(\beta\Vert\rho)=(1-\beta)\log M$ follow since the derivative of the difference is $y_*+\log M>0$ and the endpoint signs are opposite. At $z=M^{\beta-1}$ the forward term $z\exp((\log z-L(y))/a)$ is at most $z w_i^\beta$. This upper bound holds at $w_i=1$ by direct substitution and at $w_i=0$ by failed absolute continuity. The reverse term is $-\infty$ unless $w_i=1$, in which case it is at most $z$. Thus all orders and directions satisfy the same envelope. Concavity sums it to at most one. Uniform weights and $a=y_*/\log M$ attain one and violate the constraint strictly for every larger $z$. This checks the infimum, including its orientation, without using F1.

For $\rho=1/M$, rearrangement gives $(2\beta-1)\log M=H(\beta)+(1-\beta)\log(1-1/M)$ with binary entropy $H$. The bounded right side first gives $\beta\to1/2$, then tends to $\log 2$. Consequently $1-B\sim\sqrt{2/M}$ and $S\sim2/M$. T1-C's simpler feasible $z=(1-1/M)/\sqrt M$ also follows from the tangent calculation with slope $1/2$, since $e^{-D(1/2\Vert1/M)}=2\sqrt{(1-1/M)/M}\ge z$ and $z\sqrt M\le1$.

For the I1.1 scalar collision, $K=\lfloor\sqrt M\rfloor$ and $\beta=1-\log K/\log M$ give $D(\beta\Vert\rho)=\log K$ with a unique solution below $\beta$ since the derivative in $\rho$ is $(\rho-\beta)/(\rho(1-\rho))$. Here $\rho\to0$ and
$\beta\log(1/\rho)-\beta\log M=2\log K-\log M+H(\beta)+(1-\beta)\log(1-\rho)\to\log 2$.
This yields $\rho\sim1/(4M)$ and $S\sim5/(4M)$. A deterministic block partition with largest block size $K$ instead has $S=1/K$. In a block of total weight $u$, every label has forward supremum $zu$ by sending the order to infinity, including the zero case by singularity. Reverse contributes at most this at $u=1$ and is void otherwise. The optimized sum is $zK$. Both arrays have identical $B$ at every cell after matching the few small $M$, yet different exponential success exponents. Distinguishing the two arrays requires extra information. Maximal pairwise overlap suffices only with this promise.

For T1-C2 write $b$ for its scalar root, so $M^{2b}=1+(M-1)b$, $S=M^{-2b}$ and $\rho=(1-b)S$. Endpoint signs at $1/4,1/2$ hold for $M\ge9$ because $(\sqrt M-1)(\sqrt M-3)\ge0$. The tangent bound above at slope $1-b$ is equivalently the weighted arithmetic-geometric mean bound in T1-C2. At uniform weights and $a=1$ the denominator $1-\rho+\rho M=MS$ makes every forward term exactly $1/M$ at $z=\sqrt S$, and strictly larger above it. Hence $B=1-\sqrt S$ directly. The root in $(0,1/2)$ exists already for $M\ge4$, since the difference vanishes at zero with derivative $2\log M-(M-1)<0$ and is positive at $1/2$. The quoted $S\le4/M$ for $M\ge9$ follows immediately from $b\ge1/4$.

### A1.T — changing the auxiliary law, inputs and precision

For one common probability $Q$ put $d_i=D_p(P_i\Vert Q)$ and $A=\sum_i e^{-d_i}$. If $A>0$ set $r_i=e^{-d_i}/A$. The $p$th power of the objective in T1-A for weights $v$ supported on the finite $d_i$ equals $A^{1-p}\sum_{r_i>0}r_i(v_i/r_i)^p$. Jensen gives minimum $A^{1-p}$ at $v=r$. Positive mass off that support forces infinity. If $A=0$ every choice is infinite and the forward constraint is vacuous there. A uniform mixture has $A\ge1$ by $d_i\le\log M$, dealing with truncation at success one.

For fixed $v$ use any probability dominating $Q$ and all $P_i$, with densities $q,a_i$ and $h=\|(v_i a_i)_i\|_p$. The integral of $h^p q^{1-p}$ is at least $(\int h)^p$ by Jensen under $Q$, or infinite if $h$ is positive on a non-null part of $\{q=0\}$. The optimizer has density proportional to $h$. Here $\int h\ge\max_i v_i>0$. The expression $\int h$ is invariant under change of dominating law by positive homogeneity, so choosing this optimizer introduces no circularity. Both optimizations are infima. On the restricted mixture, choosing $v=w$ at a dual minimizer gives $h^p\le m^{p-1}q$ with $m=\max_i w_i a_i$. Since $m\le q$, the integrand is bounded by $m$ for $p\ge2$, giving $1-S^{1/p}\le B_{p,\mathrm{mix}}\le\min(B,T_p)$.

The same pointwise inequality with $q=\sum_i v_i a_i$ and Jensen under the mixture give $\int h\le(\int m)^{1-1/p}$, while $m\le h\le M^{1/p}m$. Taking infima over the full simplex yields $S\le1-T_p\le\min(S^{1-1/p},M^{1/p}S)$. Together with F1 these imply exactly $1-(1-B)^{1-1/p}\le T_p\le1-(1-B)^2$. Coincident laws give $B>T_p$ for finite $p$, and A1.M gives $T_{M+2}>B$ eventually. Thus $T_p$ changes the common auxiliary class. It is a comparison with the full optimization, and does not evaluate $B$ itself. For T1-F, subtracting the term at a maximizing unweighted density bounds $G_v$ by $\sum a_i-\max a_i$. At uniform weights, the interpolation bound gives at least $(\sum a_i-\max a_i)/(2M)$. Sorting makes each nonmaximum appear between one and $M-1$ times in the pair sum. This covers ties and the zero vector.

For T1-D the positive floor $d$ bounds all logs in absolute value by $\log(M/d)$. The proposed cutoff is smooth and identically one on the required cube, and the powered sum stays positive on its support even with zero weights. Fourier inversion with $t=2\pi\xi$ supplies the factor $(2\pi)^{-M}$. For each fixed $d$ the transform of the smooth compactly supported kernel is integrable, justifying Fubini. No uniform Fourier decay as $d\downarrow0$ is needed. A product telescoping sum gives $L^1$ discrepancy at most $2nd$ per density and the simplex sum gives the same bound for the norm functional. Subtracting $2nd$ before the supremum is therefore valid. Full knowledge of $\Phi_d$ encodes the joint distribution of a vector of log densities. Counting the function as one scalar answer would conflict with I1.3.

In T1-E the five absolute errors from regularization, flooring log coordinates, rounding histogram masses, restricting the weights and evaluating the norm sum are respectively bounded by $\tau/8,\tau/16,\tau/16,\tau/8,\tau/8$. The histogram bias uses a subprobability table, mass deficit at most $nL2^{-b}$ and largest rounded coordinate at most $2^{n\ell}$. The binary factor approximation accumulates at most $2m^2 2^{-c}$ before scaling because the product of all exact factors is below two. Root bisection and summation fit the displayed bit budget for $\tau=2^{-r}$ as corrected in `a0bfb55`. For a general dyadic tolerance its input length must also be charged. The stopping criterion $\tau\le T^-/(16M)$ is sufficient since $T^-\le E$ and the slack is at least $E/(4\sqrt M)$. For $E>0$ it holds once $\tau\le E/(64M)$ using $T^-\ge E/2-2\tau$. For $E=0$ the criterion cannot halt. Pairwise singularity is equivalent to this case since any positive single overlap $A$ yields product overlap at least $A^n$ and risk at least $A^n/2$. Exact zero access remains an additional requirement.

### A1.K — matching restricted experiments

For each $J$ with $|J|\le k$, the conditional distribution of the omitted labels given $A\cap J$ is independent of the true label in that intersection. On intersections of zero probability the kernel can be assigned arbitrarily. Projection and this kernel implement mutual simulation, independently on each draw. For $j\in J$ the probability of a specified projected subset $C\ni j$ is the moment of $q^{|C|-1}(1-q)^{|J|-|C|}$, a polynomial of degree $|J|-1$. Lagrange interpolation annihilates all these polynomials under the signed difference in I1.2. The leading coefficient calculation at degree $k$ distinguishes the alternatives. To check that this distinction survives equivalence on $k+1$ labels, the one-draw optimal success there is
$\sum_{j=0}^{k}(-1)^j\binom{k+1}{j+1}\mathbb E q^j/(k+1)$.
The highest coefficient is nonzero, and mutual simulation preserves optimal success.

For a sample, all labels in the observed intersection have the same likelihood. Averaging over labels bounds any worst-case success by the success of a uniform guess in that intersection, and this rule has equal success for all labels. Conditional on $u=\prod q_i$, integrating $(1-u+ut)^{M-1}$ over $0\le t\le1$ gives $f_M(u)$ including $u=0$. In particular $1-f_M(u)\le(M-1)u$ and $f_M(u)\le1/(Mu)$ for $u>0$. The undiluted A side has error at most $(1-p)^n$. On B, $\log(Mu)/n$ tends in probability to $\gamma-d$. At $\gamma=d$ and positive variance, the central limit theorem plus continuity at zero makes the strip $|\log(Mu)|\le n^{1/4}$ negligible with half the mass on each side. The two bounds give limiting success $1/2$. With zero variance $Mu\to1$ and $u\to0$ give $1-e^{-1}$. The boundary is in neither endpoint set. The stronger upper bound $S_B\le a^{-n}/M$ separates both exponential exponents for $\gamma>-\log a$. The dilution in linear growth drives the A error to zero and the B success to zero since the latter is at most $n^{c(1/a-1)}/M$ with exponent in the numerator strictly less than one. Each growth law is eventually on the intended side of $M=n^2$.

There is no contradiction with T1-D. I1.2 supplies each restriction only up to simulation, without a shared identification of its outcomes with those of any other restriction. The distribution of the entire labelled likelihood vector at a common observation is richer. All moments through $M-1$ restore this subset example by expanding $f_M$, with no such sufficiency established for general laws.

### A1.Q — deterministic scalar queries and the recovery caveat

The two-label reliability construction has fixed public reference and density vector. For two draws a disagreement is resolved by following the more reliable bit, since its odds are larger. The stated tie rule is symmetric under interchanging labels. The equal conditional error after averaging over bits is $\min(r,r')$, including $r=0$ and ties at $1/2$. Therefore the kernel entry at scales $16^{-i},16^{-j}$ divided by the geometric mean of those scales is $4^{-|i-j|}$. Equal $z_i$ imply the row-sum bound $5H^2/(3d)$. A support of size at most $k+2$ preserving $H$ gives risk at least $H^2/(k+2)$ from the diagonal alone.

For adaptive queries, simulate their answers using fixed-level integrals before choosing the partition. Each finite prefix is realizable. For the complete transcript, there are only finitely many relevant integrands at all fixed levels. On an uncountable product of unit intervals the inverse images of all rational open intervals depend jointly on only countably many coordinates, so an unused independent coordinate realizes either mixing vector. On the ordinary interval, simultaneous atomless purification for the finite signed measures gives the same result. Include ordinary Lebesgue measure to fix the mass of each partition piece. Linear dependence in dimension $k+2$ with normalization as a coordinate gives the required sparse second vector. For nonnegative extended queries, retaining an arbitrarily small fraction of the original full-support vector preserves infinite answers and weakens the diagonal lower bound by at most the square of the remaining fraction. Since the output on both inputs must lie below the smaller risk and above half the larger, $k+2\ge3d/10$. This constrains uniformly bounded scalar calls, even with exact real operations. The scale here has $\log(1/E)=\Theta(d)$, so a polynomial in the bit precision remains possible. The embedding adds deterministic private labels at $n=2$ only.

With bounded approximate queries, a positive-measure perturbation of the zero-risk input can keep every answer in any finite transcript admissible. This uses adversarial positive absolute tolerances and deterministic termination at zero. Exact flag or relative access escapes this particular argument. For recovery, $E\ge2m^2$ and $\delta=L^2/8\le E/16$. Nonnegative lower estimates of each tail with error at most $\delta$ lose at most $2\delta$ after squaring. The sum of level increments is at most $1/2$, so with the geometric discretization one gets $T\ge 4(E-\delta)/5-\delta\ge11E/16$. This suffices because $E\le1/2$ implies $(1-\sqrt{1-E})/E\le1/(1+1/\sqrt2)$ when positive.

**Implementation correction at `6918624`.** Explicitly use $v_j=\max(0,\text{certified lower endpoint})$. If a signed lower endpoint is admissible, take $L=1/4$, $\delta=1/128$, $r=b_{16}=\delta(5/4)^{16}$ constant. Then $L\le m\le2L$, $b_{17}\le1/2$, and $E=b_{16}$. Use exact tails except $v_{17}=-\delta$. These values meet the one-sided error condition alone but produce $T-E=(b_{17}-b_{16})\delta^2>0$. Clipping preserves the error guarantee. The claimed bit cost also needs a short representation of $L$, for example the largest power of two no greater than $m$. If only a long dyadic $L$ is given, charge its input length and round down to a power of two. This keeps $L\le m$ and $L>m/4$, which still suffice. These are local repairs to the algorithm. The existence of a recovery procedure and the lower bounds survive.

### A1.C — clipped tilting and inexact minimization

For each pair, the sum of its two error probabilities under any rule dominates the product overlap by pointwise comparison. Under maximum likelihood the event of error for one label lies in the union of events on which a competitor has at least its likelihood. Each such event costs at most the pair overlap. This yields $h/2\le E\le(M-1)h$. Cauchy–Schwarz on the square roots of the minimum and maximum densities bounds the squared affinity by $h_{ij}(2-h_{ij})$. Together with $\min(p,q)\le p^{1-s}q^s$ and independence this gives $C^{2n}\le2h$ and $h\le C^n$. Singular pairs and vanishing $C$ are covered.

For a maximizing pair with $C>0$, the clipped minimum $A$ is positive. Differentiation on a compact interior interval is justified by the exponential bounds on the unnormalized tilted density on each sign of $L=\log(q/p)$. The second moment bound follows from $\sup_{z\ge0}z^2e^{-z}=4e^{-2}<1$. At the left endpoint the derivative is nonnegative, hence its magnitude is bounded by integrating only the positive part, with decay coefficient $1-\delta$. At the right endpoint use the negative part. This handles the one-sided optima even when one distribution is supported on a proper subset of the other. The log penalty for the product minimum is $\max(sW,-(1-s)W)$, so its value at the mean uses the small coefficient $\delta$ in either endpoint case. Dividing the drift and standard-deviation bounds by $n/(mC)$ gives at most $1/3+16\sqrt2<24$ because $m^2\le4\sqrt n$. Jensen thus gives the claimed second term in $T$ after division by four. The first term gives the missing converse implication $T\to0\Rightarrow C^n\to0$.

Subsequences with bounded $-\log C$ have a vanishing exponent correction. Those with $-\log C\to\infty$ have all three error exponents tending to infinity by $E\le(M-1)C^n$ and bounded $\log(M-1)/n$. This handles oscillation and exact zeros. For the matched binary example the probability of any rival is $1-(1-u)^{M-1}$ and the conditional error on that event lies in $[1/2,1]$. It follows that the possible exponential error exponents span the two claimed endpoints $a$ and $\max(0,a-\gamma)$. At equality of rate and $a$, $Mu\to1$ on the independent-rival side, giving limiting success $1-e^{-1}$. In linear growth $u=(n+1)^{-1/2}$ makes $Mu\to\infty$ and $T\to0$, verifying failure of the full rate test.

For I2.3 convexity on the closed interval with the actual one-sided limits bounds the clipping loss by $D^{-2}$. When a comparison discards the minimizer on the right, convexity bounds the drop from the three-quarter point to that minimizer by at most half the drop between the comparison points. Misordering implies that drop is at most $2\eta$. The left case follows by reflection. Loss is thus at most $\eta$ per step. Since $(3/4)^{16}<1/64$, after $16b$ comparisons the interval width is below $D^{-6}$. The derivative bound $2D^2$ gives remaining error at most $2D^{-4}$. The stated constant $4D^{-2}$ holds already at $b=1$, and $(16b+1)2^{-4b}+2\cdot2^{-2b}$ decreases thereafter. The resulting $0\le C-x\le5D^{-2}$ implies $|C^n-x^n|\le5nD^{-2}\to0$. Exact zero classification at fixed $n$ is unnecessary for this exponent and convergence result. It would require extra justification for test 1.

## Tightness and cost

| Test | Original mixture | T1 power norm, $p=M+2$ | Scope of I1 and I2 |
| --- | --- | --- | --- |
| Finite | $1-\sqrt S\le B\le E$ conditional on F1. Exact lower equality occurs in A1.M. | Same interval and slack at least $\sqrt S E/4$ above its lower endpoint. | A1.K and A1.Q exclude this accuracy only for the specified inputs. A1.C need not yield any fixed fraction of $E$. |
| Error exponent | Both limits agree with $E$ under both laws by F1. | Both limits agree under both laws. Simultaneous zeros and a log gap at most $\log 2$ otherwise suffice. | A1.C recovers both linear limits. The sharp exponential interval for either limit $L$ is $[\max(0,L(-\log C)-\gamma),L(-\log C)]$. A1.K prevents universal recovery from fixed arity in exponential growth. |
| Success exponent | A1.M attains $\gamma/2$ versus $\gamma$ for both limits in exponential growth. Linear limits are zero. | Both limits agree with the true ones under both laws since $S\le1-T_p\le2S$. | Both A1.C limits are zero, which always suffices in linear growth. A1.M and A1.K prevent recovery from $B$ alone and fixed arity respectively in exponential growth. |
| Reliable and strong sets | Each equals the true set under either law by F1. | Same pointwise equivalences at every positive rate, including boundaries, by the finite interval. | A1.K separates the two sets in each regime. A1.C gives an empty strong set and reliable set exactly where $C^n\to0$, potentially too large in both regimes. |

The results concern both lower and upper limits independently, with $-\log 0=+\infty$. All costs below exclude the implementation costs of the stipulated individual-observation integrals. The latter can depend arbitrarily on the sampling laws.

| Model | General cost | Exponential growth | Linear growth |
| --- | --- | --- | --- |
| T1-D | $O(M)$ expression with a continuum of frequencies, one transform on $M+1$ variables, two integrals of dimension $M$, $M+1$ decision variables and $M+3$ constraints. | $O(e^{n\gamma})$ dimensions | $O_\gamma(n)$ dimensions |
| T1-E | For $D_0=2+nM/\tau$, dense table calls, work and storage bounded by $\exp(O(M\log D_0))$, with $O((n+M)\log D_0)$ fractional input bits per bin. | $\exp(O_\gamma(e^{n\gamma}(n+\log(1/\tau))))$ | $\exp(O_\gamma(n\log(n/\tau)))$ |
| I1 restrictions | $O(M^k)$ entire experiments for fixed $k$ with unlimited postprocessing. The scalar obstruction at $n=2$ needs at least $3d/10-2$ calls on its scales. | $O(e^{kn\gamma})$ restrictions. No growing-$n$ scalar inference. | $O_\gamma(n^k)$ restrictions. No growing-$n$ scalar inference. |
| I2.3 | One scalar minimization per pair. For $b=\lceil\log_2(n+1)\rceil$, $O(M^2b)$ calls of $O(b)$ bits each, $O(M^2 b(b+\log M)+n^2b^2)$ external bit work and $O(nb+\log M)$ bits. | $O_\gamma(e^{2n\gamma}bn+n^2 b^2)$ work | $O_\gamma(n^2 b^2)$ work |

In I2.3 the ceiling exponent fits in $O(b)$ bits for $x>0$ since $x\ge D^{-6}$. Storing the dyadic as significand and exponent avoids filling the intervening zero bits. In I1.4 the geometric levels share a power-of-two denominator of $O(1+\log(1/L))$ bits when $L$ has short encoding. The same is possible for the tail estimates. This permits streaming the sum within the stated cubic bit-work bound. Neither conclusion proves polynomial evaluation of T1.

## Literature comparison

* [Tomamichel and Hayashi, equation (64) and Appendix A, Lemma 29](https://arxiv.org/pdf/1511.04874#page=13) give the finite-alphabet optimization over $Q$ in A1.T at **fixed** $v$. Take the joint law $v_iP_i$ and the reference uniform label times $Q$. Subtracting $\log M$ from the joint Rényi divergence removes the reference normalization. [Sason and Verdú, equation (165), Theorem 11 and equations (177)–(178)](https://arxiv.org/pdf/1701.01974#page=21) give the fixed-prior probability comparison and a sharper piecewise-linear version. The elementary interpolation and dual minimization explain the related minimax consequence. These sources do not settle the transform cost.
* [Vazquez-Vilar et al., equations (12)–(14) and Theorem 1](https://guillen-it.github.io/files/journals/metaconverse.pdf#page=3) recover the fixed-prior optimum using an optimized binary test against a product reference. Their exact auxiliary involves the maximum likelihood integral. The resulting identity alone would not meet the brief's computational exclusion.
* [Polyanskiy and Verdú, equations (34)–(35)](https://arxiv.org/pdf/1309.0141#page=5) use a common output law for the separate binary decisions. [Bruno, Vandenbroucque and Esposito, Theorem 1, equation (5)](https://arxiv.org/pdf/2601.09550#page=3) use both Rényi directions for mutually absolutely continuous binary product laws. A1.M has singular reverse directions, handled directly from the frozen definition. Neither cited calculation provides the optimized private-mass witness.
* [Dvoretzky, Wald and Wolfowitz, Theorem 1, equation (2), p. 256](https://pmc.ncbi.nlm.nih.gov/articles/PMC1063176/pdf/pnas01553-0040.pdf#page=1) gives exactly the simultaneous partition identity needed on the ordinary unit interval. Apply it with constant mixing probabilities, once for each transcript realization. The adaptive transcript and separation of risks require additional arguments.
* [Zhou and Li, equations (7)–(10), Theorem 2.1 and Corollary 1](https://arxiv.org/pdf/1812.11269#page=4) supply the tilted overlap identity, with their log ratio opposite to I2's, and a refined bound under moment and variance assumptions. Their i.i.d. corollary fixes the two one-observation laws. I2's clipped argument avoids an assumption of a common interior optimum along the array. Equation (11) there is a comparison with an earlier lower bound.
* [Bhattacharyya et al., Proposition 3, Theorem 5 and Definition 7](https://arxiv.org/pdf/2502.10527#page=4) give a product-overlap lower comparison and a deterministic approximation scheme using ratio sparsification for two explicitly represented finite product distributions. This is relevant to the pair proposal but supplies neither arbitrary-law oracle access nor the many-label minimax optimization. For the normalization in T1-D, the [Fourier inversion theorem and Schwartz corollary in Gressman's notes](https://www2.math.upenn.edu/~gressman/analysis/14-inversion.html) use frequencies $\xi=t/(2\pi)$.

I did not identify an exact prior statement in these sources for the saturation, matched-subexperiment or adaptive scalar lower bounds. Priority is unresolved.

## Independent exact checks

No author numerical data were claimed at the audited revisions. I independently checked small finite identities and the signed-tail failure with exact rational arithmetic. These are consistency checks only. The following command used Python 3.14.10 and exited 0.

```sh
python3 - <<'PY'
from fractions import Fraction as F
from itertools import product
from math import prod
# Compare the two-draw likelihood optimum and all moments of degree below three.
A, D = [(F(0), F(1,4)), (F(2,3), F(3,4))], [(F(1,3), F(3,4)), (F(1), F(1,4))]
def mass(law, x, j):
    if not (x >> j) & 1:
        return F(0)
    k = x.bit_count()
    return sum(w*q**(k-1)*(1-q)**(4-k) for q,w in law)
def success(law):
    p = [[mass(law, x, j) for j in range(4)] for x in range(16)]
    return sum(max(u*v for u,v in zip(x,y)) for x,y in product(p,repeat=2))/4
for k in range(1,4):
    for j in range(k):
        for x in range(1<<k):
            def marginal(law):
                return sum(mass(law, x+(y<<k), j) for y in range(1<<(4-k)))
            assert marginal(A) == marginal(D)
for law in (A,D):
    m = [sum(w*q**k for q,w in law) for k in range(4)]
    assert success(law) == 1 - F(3,2)*m[1]**2 + m[2]**2 - m[3]**2/4
    print("third moment and success",m[3],success(law))
# Exact overlap of two binary labels on reliability levels including zero and one half.
for r in [(F(0), F(1,2)), tuple(F(1,16**j) for j in range(1,9))]:
    w = [F(4**j,sum(4**i for i in range(len(r)))) for j in range(len(r))]
    p = [(v*x,v*(1-x)) for u,v in zip(r,w) for x in (u,1-u)]
    e = sum(min(a*c,b*d) for (a,b),(c,d) in product(p,repeat=2))/2
    assert e == sum(a*b*min(x,y) for (x,a),(y,b) in product(zip(r,w),repeat=2))
    print("binary risk",e)
# Negative tail lower endpoints, if allowed. The single constant level is dyadic.
delta = F(1,128)
b = [delta*F(5,4)**k for k in range(20)]
e = b[16]
assert F(1,4) <= e <= F(1,2) and b[17] <= F(1,2)
print("overshoot", (b[17]-e)*delta**2)
# Polynomial checks on integral vectors. No floating roots.
count = 0
for M in range(2,6):
    p = M+2
    for x in product(range(5), repeat=M):
        s, z, h = sum(x), max(x), sum(j*u for j,u in enumerate(sorted(x,reverse=True)))
        r = sum(u**p for u in x)
        assert z**p <= r <= min(M*z**p,z**(p-1)*s)
        assert r <= (s-F(h,2*(M-1)))**p
        count += 1
print("norm and pair checks", count)
assert F(3,4)**16 <= F(1,64)
PY
```

```text
third moment and success 2/9 469/648
third moment and success 5/18 929/1296
binary risk 8/25
binary risk 20389/12509617192960
overshoot 152587890625/36028797018963968
norm and pair checks 3900
```

## Formal verification and scope review

**A1.R, sketch.** I inspected the source at `c815492ad1626f6ce0b3d45eff6391b7fc859a0b2f81d4e4d36548a4741e072e` with the frozen definitions and `Statement.FormalRules`. In [Realization](../../Statement/Realization.lean), `common` needs measurable singletons, which is satisfied in the witness on $\mathbb N$. The upper bound `ceiling` has no such restriction. The decoder is defined on every sample, including impossible samples containing several distinct labels. On the support of a given law every nonblank symbol identifies that label. The all-blank outcome has probability $q^n$, so its contribution is $q^n(1-1/M)$. The inverse choice of $q$ is in $[0,1]$ even at the two endpoints. The table is chosen before the path and before any rate. The artificial zero value on invalid indices never affects a path tending to infinite $M$. The construction multiplies each valid table entry by $1-1/M$, hence preserves all limiting values. It cannot be used by itself to preserve a success exponent. A table identically one illustrates the difference.

In [Transfer](../../Statement/Transfer.lean), `Accurate` assumes precisely $r\in[0,1]$ and $1-\sqrt{1-r}\le b\le r$. The inversion needs $1-b\ge0$, which follows from the upper bound. Conversely $0\le b\le r\le1-(1-b)^2$ forces $r\in[0,1]$ and the original square-root inequality. The sufficient and necessary tests include equality and both tolerance endpoints. The limit statement needs the comparison only eventually along an arbitrary filter. It proves no application to a specific numerical procedure by itself.

I checked [E1](E1_coord_01.md), [L1](L1_coord_01.md) and [N1](N1_coord_01.md) again at `6e6e034`. Their grid and insertion-window examples and the four scalar threshold implications follow as sketches. The right-closed endpoint is required in both grids. Linear ceiling error in the rate coordinate is below $1/n$, and exponential ceiling error is bounded by $e^{-n\gamma}/n$ by $\log(1+x)\le x$. Thus the prescribed windows eventually include the intended rate and exclude any different fixed rate. Set inclusion gives both first and permanent sample-size inequalities, even for empty sets with the stated infinity conventions. The interval is sharp given only the stated scalar inequalities. Extra information such as the ceiling $1-1/M$ can narrow it. Neither an arbitrary table nor its convergence test evaluates a bound from the laws.

The following locations are the exact declaration types at `c815492`. In each row use the module and namespace of the linked source. The auditor is `audit`. The coordinator owns compilation, transitive axioms and both kernel checks. No exit status, transitive axiom list or replay result is asserted here.

| Claim | Module | Declaration and exact source type | Audit scope |
| --- | --- | --- | --- |
| A1.R | Statement.Realization | [ceiling](../../Statement/Realization.lean#L18-L19) | All frozen experiments |
| A1.R | Statement.Realization | [common](../../Statement/Realization.lean#L27-L30) | Measurable equal-mass singleton |
| A1.R | Statement.Realization | [reveal_risk](../../Statement/Realization.lean#L75-L76) | Exact risk for $q\in[0,1]$ |
| A1.R | Statement.Realization | [exact_range](../../Statement/Realization.lean#L114-L115) | Existence on $\mathbb N$ at every valid cell |
| A1.R | Statement.Realization | [realize_paths](../../Statement/Realization.lean#L142-L144) | All divergent label-count paths for one family |
| A1.R | Statement.Realization | [realize_rates](../../Statement/Realization.lean#L175-L180) | Both growth laws simultaneously |
| A1.R | Statement.Transfer | [interval](../../Statement/Transfer.lean#L15-L16) | Inversion with explicit $r\le1$ |
| A1.R | Statement.Transfer | [interval_iff](../../Statement/Transfer.lean#L27-L28) | Exact scalar comparison |
| A1.R | Statement.Transfer | [finite](../../Statement/Transfer.lean#L38-L42) | Four one-way implications for each tolerance |
| A1.R | Statement.Transfer | [limits](../../Statement/Transfer.lean#L55-L58) | Convergence to zero and one separately |

The pinned toolchain is `leanprover/lean4:v4.37.0-rc1`. Use the following replication commands at the recorded revision.

```sh
for name in ceiling common reveal_risk exact_range realize_paths realize_rates
do
  bash scripts/verify.sh theorem Statement.Realization "MinimaxTesting.Realization.$name"
done
for name in interval interval_iff finite limits
do
  bash scripts/verify.sh theorem Statement.Transfer "MinimaxTesting.Transfer.$name"
done
```

As a scope cross-check for A1.T, [PowerScalar](../../Statement/PowerScalar.lean) and [PowerFinite](../../Statement/PowerFinite.lean) at `5ee0705` include $p\ge1$ interpolation, nonnegative coordinates including zeros, and a dominating one-observation probability. `MinimaxTesting.Experiment.powerConverse_finite` asserts the stated margin and success factor at $p=M+2$ for the product integral. The integral is still a product-space object. The formal transform and its evaluation are separate requirements. [A2](A2_refcheck_01.md) owns the detailed finite power and exponent declaration review. The other audited sketches had no exact Lean declaration at their assigned revisions.

## Outcome

The correction at `6e6e034` enforces nonnegative tail estimates and short power-of-two scale input. I rechecked both changes against A1.Q. They resolve the reported implementation caveat. The correction at `a0bfb55` similarly resolves the tolerance issue for T1-E.

I found no remaining mathematical contradiction within the stated scopes. Formal verification of the audited claims is pending. In particular, the full mixture can lose success exponent on the A1.M array, while the stronger T1 comparison uses more than the scalar mixture. No argument here excludes arbitrary precision-dependent or randomized methods with richer joint inputs. The open work is to verify the transform and a costed evaluation scheme, check each proof dependency, and formalize the negative witnesses. Continue from [T3](T3_construct_02.md), [T2](T2_coord_01.md) and the [board](../BOARD.md).
