# T1_construct_01 · Power norms and the full mixture

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T1_construct_01 (T1) |
| Agent and date claimed | construct, 2026-12-21 |
| Starting revision | `0110369fe1b93810fab1290862ad7383290cf5b4327971776c61b0d8869afd8a`. Published in `8d8d851`. |
| Exact question and method | Can power means of weighted likelihoods, evaluated using transforms of individual observations, give a comparison with the full mixture covering all four tests and both cost targets? All experiments, both growth laws. Examine the full mixture success exponent separately. |
| Dependencies and their verification status | F1 unverified. The derivations use the attained dual maximum-likelihood formula and full mixture comparison from F1. None of the new measure identities, optimization or numerical guarantees have passed independent verification. |

Fix the entire two-index array of arbitrary experiments $E_{n,M}$ of the brief while varying $\gamma>0$. Select $M=\lceil\exp(n\gamma)\rceil$ or $M=\lceil n\gamma\rceil\ge2$ on each path. Every comparison below holds separately at each pair $(n,M)$ and also applies pathwise to any varying sequence. Write $E=e_n^\star$, $S=1-E$, $B$ for the entire mixture converse and $P_i=R_i^{\otimes n}$. Uniform guessing gives $S\ge1/M$. All logarithms are natural except where the base is specified.

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| T1-A | For every frozen experiment and real $p\ge2$, the forward order-$p$ converse optimized over arbitrary common auxiliary laws equals $T_p$ defined below. The restricted mixture and the full mixture satisfy the loss bounds below. | sketch | Common auxiliary comparison | F1 dual and mixture comparison |
| T1-B | For every such experiment, $S\le1-T_p\le\min(S^{1-1/p}, M^{1/p}S)$. For $p=M+2$ this gives all four tests against $E$. | sketch | Norm interpolation | F1 dual |
| T1-C | The full mixture can have success exponent exactly $\gamma/2$ while the true exponent is $\gamma$ along every exponential growth path of one fixed array. Both success exponents always vanish on linear paths. | sketch | Explicit admissible constraint for all weights, orders and directions | F1 mixture accuracy |
| T1-C2 | For every $n\ge1$, $M\ge9$, the common/private construction can give $B=1-\sqrt S$ exactly with $1/M\le S\le4/M$. | sketch | Weighted AM–GM and a continuous scalar equation | F1 mixture accuracy |
| T1-D | The single-observation transform below gives $T_p$ for arbitrary sampling laws, even with zeros in densities and weights. | sketch | Fourier inversion and controlled regularization | Product density identity, Fourier inversion |
| T1-E | For $p=M+2$ the stated histogram algorithm provides an absolute $\tau$ approximation to $T_p$ in the indicated oracle model. The stronger output tolerance below suffices for all four tests. | sketch | Scalar quantization and convolution | T1-B, T1-D regularization |
| T1-F | The stated pair-overlap inequalities hold for all experiments. | sketch | Pair comparison below | F1 dual |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `8d8d851` | Test a common forward order, then change the auxiliary to the optimizer for that order. | T1-A, T1-B | Fixing the order and keeping only mixtures cannot repair the success exponent in T1-C. | A single optimized auxiliary suffices for the comparison with the full mixture. |
| 2026-12-21, `8d8d851` | Consider Mellin inversion of a pivot likelihood ratio. | Direct negative powers can be infinite on the zero set of a competing law. | The proposed common complex contour with strictly positive real parts for the Mellin variables would require integrability of negative density powers. | Replace the pivot by bounded regularized log densities and use Fourier inversion. |
| 2026-12-21, `cf90f81` | Derive transform and deterministic histogram evaluation. | T1-D, T1-E | Dense histograms contain exponentially many entries in $M$. | The analytic formula uses bounded dimension at each $M$. Randomized evaluation via pair proposals was relayed to T2. |
| 2026-12-21, `5ee0705` | Compile scalar interpolation, integrated bounds and the finite comparison. Refine the witness to exact saturation. | T1-B local compiler exit 0. T1-C2 sketch. | Axiom and replay checks pending. | The finite power comparison depends only on the formal dual result and included lemmas. |
| 2026-12-21, `5ee0705` | Restrict evaluation tolerance to powers of two after a reviewer flagged arbitrary dyadic input length. | T1-E has explicit precision budget without a hidden denominator. | Polynomial evaluation still open. | A general requested tolerance can be rounded down to the next such power. |

### T1-A. Comparison with the full optimization

Take any probability measure $\nu$ dominating the $P_i$ and write $a_i=dP_i/d\nu$. For simplex weights $v$ define

$$F_p(v)=\int\|(v_i a_i)_i\|_p\,d\nu,\qquad S_p=\min_v F_p(v),\qquad T_p=1-S_p.$$

This representation is for the argument only. T1-D gives the transform used to define the answer from the one-observation laws. Positive homogeneity and change of density make $F_p$ independent of $\nu$ (compare two choices through their average). The triangle inequality gives a Lipschitz constant of one in $\ell_1$ for $F_p$, so the minimum exists.

Let $B_{p,\mathrm{mix}}$ keep exactly the original optimization over common mixture weights $w$, with just the forward order $p$ in each term. This is an intermediate quantity. For a fixed common law $Q$, let $d_i=D_p(P_i\Vert Q)$ and $A=\sum_i\exp(-d_i)$. The forward constraint on $s=1-\varepsilon$ is $s\le A^{-(1-1/p)}$. When $A=0$ this upper bound means infinity. For all $Q$,

$$A^{-(1-1/p)}=\inf_v\left(\sum_{i:v_i>0}v_i^p\exp((p-1)d_i)\right)^{1/p}.$$

Indeed any positive weight on an infinite $d_i$ makes this expression infinite. Otherwise Hölder applied to $\sum_i v_i$ gives the lower bound, and weights proportional to $\exp(-d_i)$ attain it when $A>0$. If all $d_i$ are infinite, every admissible $v$ has infinite objective. The optimizing weights $v$ here need not equal the mixture weights $w$. At least one mixture, for example the uniform mixture, has $A\ge1$ since $d_i\le\log M$ there. Thus taking the infimum over common laws in either class gives a success upper bound at most one, including the case of a zero error infimum.

Taking the infimum over **all** common laws $Q$ permits interchanging two infima. At fixed $v$, use a common dominating probability for all $P_i$ and $Q$, and put $q=dQ/d\nu$, $h=\|(v_i a_i)_i\|_p$. The objective to the power $p$ is $\int h^p q^{1-p}\,d\nu$ with zero on $h=q=0$ and infinity on $h>0=q$. Hölder gives the lower bound $(\int h)^p$. The common law of density $h/\int h$ relative to any original dominating probability for the $P_i$ attains it. This proves the claimed identity for $T_p$. The new law is derived with one weight vector for the whole experiment.

To bound the cost of the two changes, take $w$ minimizing the dual integral from F1, $Q=Q_w$ and $v=w$. Write $q=\sum_i w_i a_i$, $m=\max_i w_i a_i$. The last integral is at most

$$\int q(m/q)^{p-1}\,d\nu\le\int m\,d\nu=S$$

with zero integrand at $q=0$. The original mixture includes every one of the restricted forward terms among its per-label choices, including the zero terms for failed absolute continuity. Thus

$$1-S^{1/p}\le B_{p,\mathrm{mix}}\le\min(B,T_p),\qquad
\max(B,T_p)\le E.$$

The final $T_p\le E$ also follows from T1-B. Each of the changes from $B$ to $B_{p,\mathrm{mix}}$ and from there to $T_p$ therefore has absolute size at most $S^{1/p}-S$. For a sharper direct comparison, F1 and T1-B give

$$1-(1-B)^{1-1/p}\le T_p\le 1-(1-B)^2.$$

These comparisons do not assert that $B$ and $T_p$ are ordered. Coincident laws give $B=E=1-1/M$ by taking $p\to\infty$ in the forward terms, whereas $T_p=1-M^{1/p-1}$ at finite $p$. T1-C reverses the ordering eventually when $p=M+2$.

### T1-B. Norm interpolation and the four tests

For $u_i\ge0$, put $m=\max_i u_i$ and $q=\sum_i u_i$. Summing $u_i^p\le u_i m^{p-1}$ and separately $u_i^p\le m^p$ gives

$$m\le\|u\|_p\le\min(m^{1-1/p}q^{1/p},M^{1/p}m).$$

For every $v$, the integral of $m$ with $u_i=v_i a_i$ is at least $S$ by F1. Evaluating the upper bounds at a minimizing $v$ for the dual and using Hölder with $\int q=1$ gives the two bounds on $S_p$. In particular, $T_p\in[0,1]$.

Use $p=M+2$ from now on. Then $M^{1/p}\le2$ because $M\le 2^{M+2}$. Consequently

$$\tfrac12 E\le 1-\sqrt S\le 1-S^{1-1/p}\le T_p\le E,\qquad S\le1-T_p\le 2S.$$

The error logarithms, when finite, differ by at most $\log 2$ and the errors vanish at precisely the same indices. The success logarithms differ by at most $\log 2$ and are always finite. Division by $n$ and taking both lower and upper limits proves the stated comparisons also for oscillating sequences and infinite exponents. In fact $1-T_p\le M^{1/(M+2)}S$ and the multiplicative constant tends to one under either growth law. Also

$$0\le E-T_p\le S^{1-1/p}-S\le 1/p,$$

where the last step uses the tangent to $x^{1-1/p}$ at $1$. This preserves the full set of subsequential limits. For $0<\varepsilon<1$, $T_p\le1-(1-\varepsilon)^{1-1/p}$ suffices for $E\le\varepsilon$, whose necessary condition is $T_p\le\varepsilon$. For $E\ge1-\varepsilon$ a sufficient condition is $T_p\ge1-\varepsilon$ and a necessary one is $T_p\ge 1-\min(\varepsilon^{1-1/p},M^{1/p}\varepsilon)$. They apply pointwise without monotonicity. These are separate one-sided tests.

### T1-C. Sharp success-exponent loss in the original full mixture

This witness is an array of admissible experiments for testing a universal assertion. For every $(n,M)$ let $\delta=1/M$, and give law $R_i$ mass $(1-\delta)^{1/n}$ at a common symbol and all remaining probability at its own distinct symbol. The $P_i$ share mass $1-\delta$ at the all-common sample. Their other supports are disjoint. Uniform guessing at the all-common sample and exact identification elsewhere give $S=\delta+(1-\delta)/M$, since some label has conditional success at most $1/M$ at the common sample under every decision rule.

Take $s=(1-\delta)M^{-1/2}$, $\varepsilon=1-s$, and consider arbitrary common $w$. At label $i$ with $w_i>0$ the forward contribution for $t=\lambda-1>0$ is

$$s\left(\frac{s}{1-\delta+\delta w_i^{-t}}\right)^{1/t}.$$

If $w_i^{-t}\le M$ the denominator is at least $1-\delta$ and $M^{-1/2}\le w_i^{t/2}$. If $w_i^{-t}\ge M$ it is at least $\delta w_i^{-t}$ and $s\le M^{-1/2}\le\delta w_i^{-t/2}$. Thus both cases give at most $s\sqrt{w_i}$. A zero weight gives forward contribution zero. The reverse direction is infinite in divergence unless $Q_w=P_i$ because $Q_w$ otherwise has positive mass on another private support. In the exceptional case its contribution is $1-\varepsilon^{t/(1+t)}\le s=s\sqrt{w_i}$. The supremum over each label's two directions and all orders is therefore bounded by the same quantity. Cauchy–Schwarz gives an upper bound of $s\sqrt M=1-\delta$ for the entire sum, uniformly in $w$.

Hence $s\le1-B\le\sqrt S$ by admissibility and F1. For exponential $M$ this squeezes the success exponent to $\gamma/2$ while $S$ has exponent $\gamma$. For linear growth, $S\ge1/M$ and $1-B\ge S$ force both success exponents to zero on every array. The exponential obstruction extends to every bound that never exceeds $B$ on this witness. It leaves open improvements changing the auxiliary class, including T1-A.


### T1-C2. Exact saturation of the original accuracy lower bound

The witness can be sharpened to equality for every $n$ and $M\ge9$. Keep the construction of T1-C with a different private probability. Choose $\beta\in[1/4,1/2]$ satisfying $M^{2\beta}=1+(M-1)\beta$. Existence follows by continuity since $\sqrt M\le(M+3)/4$ for $M\ge9$ and $M\ge(M+1)/2$. Put $S=M^{-2\beta}$, $\delta=(1-\beta)S$ and $s=\sqrt S=M^{-\beta}$. Then $1-\delta=M\beta S$, so the true success probability $\delta+(1-\delta)/M$ equals $S$ as required.

For every positive $w_i$ and $t>0$, weighted arithmetic-geometric mean gives

$1-\delta+\delta w_i^{-t}
=S[\beta M+(1-\beta)w_i^{-t}]
\ge S M^\beta w_i^{-t(1-\beta)}
=s w_i^{-t(1-\beta)}.$

The forward contribution is therefore at most $s w_i^{1-\beta}$. The zero-weight and reverse cases have the same bounds as in T1-C. By concavity, the sum is at most $sM^\beta=1$, certifying $B\le1-\sqrt S$. F1 supplies equality. Since $1/M\le S\le4/M$, the exponential success exponents have the same strict gap as in T1-C. The case $M<9$ can use the original witness on any fixed array.

### T1-D. Exact transform

Take $\mu=M^{-1}\sum_iR_i$, and densities $f_i=dR_i/d\mu$ modified on a null set so $0\le f_i\le M$ everywhere. For $0<d\le1$ write $g_i=(1-d)f_i+d$, $H=n\log(M/d)$ and

$$\Phi_d(t)=\int\exp\!\left(i\sum_j t_j\log g_j(x)\right)\,d\mu(x),\qquad t\in\mathbb R^M.$$

Choose a fixed smooth $\chi$ equal to one on $[-1,1]$ and zero outside $[-2,2]$. For example, for $b(t)=\exp(-1/t)$ on $t>0$ and zero elsewhere, take $\chi(s)=b(4-s^2)/(b(4-s^2)+b(s^2-1))$. Define the law-independent kernels

$$K_{v,H}(z)=\left(\sum_j v_j^p e^{p z_j}\right)^{1/p}\prod_j\chi(z_j/H),
\qquad
\widehat K_{v,H}(t)=\int_{\mathbb R^M}e^{-it\cdot z}K_{v,H}(z)\,dz.$$

Then the claimed tensorized answer is

$$T_p=1-\min_v\sup_{0<d\le1}\left[
\operatorname{Re}\frac{1}{(2\pi)^M}\int_{\mathbb R^M}
\widehat K_{v,H}(t)\Phi_d(t)^n\,dt-2nd\right].$$

Indeed at least one $v_j>0$, so $K$ is smooth and compactly supported. Fourier inversion holds everywhere and $\widehat K$ is integrable. For the proof, if $Z$ is the sum of $n$ independent copies of $(\log g_j(X))_j$ with $X\sim\mu$, its coordinates belong to $[-H,H]$ and its characteristic function is $\Phi_d^n$. Fubini applies by absolute integrability and identifies the transform integral with $\mathbb E K(Z)$, the value $F_{p,d}(v)$ with regularized densities. For each $j$, $\int|g_j-f_j|\,d\mu\le2d$, so the product densities differ in $L^1$ by at most $2nd$ by telescoping with independent factors of integral one. The norm triangle inequality gives $|F_{p,d}(v)-F_p(v)|\le2nd$ uniformly in $v$. Thus the inner expression never exceeds $F_p(v)$ and tends to it at $d\downarrow0$. No continuity assumption on the original measures or lower bound on the $v_j$ is used.

The only occurrence of the laws in the transform is a single **function** of $M+1$ real variables given by a one-observation integral. The two auxiliary integrations have dimension $M$ each. There is one optimization over $M$ weights with $M$ inequalities and one equality, and a scalar supremum with two inequalities. The arithmetic expression uses $O(M)$ terms counting the density vector and reusing $\mu$. Integer powers are counted as powers in the analytic expression. Numerical powering takes additional work. There is a continuum of frequencies in this expression, so it gives no reduction to finitely many scalar law summaries. Counting a function-valued transform as one scalar oracle call would be incorrect.

### T1-E. Explicit deterministic evaluation and precision

Here is one deliberately dense evaluation using convolutions of the same log vectors. Fix $\tau=2^{-r}$ with integer $r\ge2$ for absolute error. Use $p=M+2$ and $d=\tau/(16n)$, so evaluating $F_{p,d}$ in place of $F_p$ costs at most $\tau/8$. Write

$$\ell=\lceil\log_2(M/d)\rceil,\qquad
h=2^{-\lceil\log_2(16n/\tau)\rceil},\qquad
J=\lceil\ell/h\rceil,\quad L=(2J+1)^M,\quad D=(2nJ+1)^M.$$

Round each $\log_2 g_j$ down to a multiple of $h$. Assume access to one-observation integral enclosures for the resulting joint bins under $\mu$. These are intersections of $M$ half-open log-density intervals, with the last endpoint included if necessary. The costs of deriving $\mu$, evaluating its densities and integrating the bin indicators belong to the oracle and can depend arbitrarily on the laws. A dense table takes $L$ calls. A query may use the average of $M$ individual law integrals instead of one under $\mu$. Round each probability down with total error at most $2^{-b}$ per bin, where

$$b=n\ell+\lceil\log_2(16nL/\tau)\rceil.$$

For example request an interval of width $2^{-b-1}$ and round its nonnegative lower endpoint down to $b+1$ fractional bits. Use $n-1$ successive convolutions of this subprobability histogram. The discarded mass in the final histogram is at most $nL2^{-b}$. Bin indices in the final histogram are vectors $k\in[-nJ,nJ]^M$.

For each $v$ evaluate the expectation of $\|(v_j 2^{hk_j})_j\|_p$ against this table. Log rounding decreases the exact regularized norm by at most the fraction $1-2^{-nh}\le nh\le\tau/16$ and its expectation before rounding is at most one. Histogram probability errors cost at most $2^{n\ell}nL2^{-b}\le\tau/16$. The weights can be restricted to the simplex grid of denominator $N=\lceil16M/\tau\rceil$. Rounding down and distributing the leftover grid units gives a point within $2M/N$ in $\ell_1$. By the Lipschitz bound on $F_{p,d}$ this adds at most $\tau/8$. Let $W=(N+1)^M$ bound the number of grid candidates. Evaluate each bin norm to absolute $\tau/8$ and sum with exact dyadic arithmetic. Taking the minimum and subtracting from one then approximates $T_p$ to better than $\tau$.

For the last arithmetic step, $2^{hk_j}$ is $2^a$ times a power of two with exponent a dyadic fraction in $[0,1)$. Repeated square roots of 2 evaluated on $[1,2]$ by dyadic bisection give the binary factors $2^{2^{-r}}$ for $1\le r\le m=\log_2(1/h)$. Downward rounding to $c$ bits has cumulative error at most $m2^{-c}$ per factor by the square-root Lipschitz bound on this interval. The error of a product of a subset, computed exactly with downward-rounded factors, is at most $2m^2 2^{-c}$ by telescoping since the exact full product is at most two. Taking $c=n\ell+\lceil\log_2(64m^2/\tau)\rceil$ suffices after rescaling by $2^a$. Coordinate errors of size $\tau/32$ perturb the norm by at most $\tau/32$ since the weights sum to one. Integer powers and rational sums are exact and the final $p$th root can be bisected on $[0,2^{n\ell}+1]$ to error $\tau/32$. All intermediate bit counts are polynomial in $n,M,b$. Entries after $n$ convolutions have at most $n(b+1)$ fractional bits. The grid can be streamed.

Thus a direct algorithm has at most $L$ bin queries and $O((nLD+WD)\operatorname{poly}(n,M,b))$ bit work outside the oracle with $O((L+D)\operatorname{poly}(n,M,b))$ bits of storage. Generation of the bin descriptions costs $O(ML)$ coordinate intervals. For compact scaling let $C=2+nM/\tau$ so $\ell=O(\log C)$, $b=O((n+M)\log C)$. This method misses the polynomial-in-$M$ target.

To use a numerical answer in the four tests, if $|t-T_p|\le\tau$ take $T^-=\max(0,t-\tau)$. Then $T_p-2\tau\le T^-\le T_p$. The extra margin from $p\ge4$ satisfies

$$\sqrt S-S_p\ge\sqrt S(1-S^{1/4})\ge\sqrt S E/4\ge E/(4\sqrt M).$$

Thus $\tau\le E/(16M)$ suffices both for finite accuracy and for $1-T^-\le 2S+2\tau\le(2+1/8)S$. This choice can be certified without $E$ by an interval refinement rule $\tau\le T^-/(16M)$. When $E>0$ it is met at $\tau\le E/(64M)$ since $T_p\ge E/2$. Halving $\tau$ costs $O(1+\log(M/E))$ rounds. If $E=0$ the output $T^-$ is always zero, but this adaptive rule needs a separate exact zero test to halt. The necessary and sufficient zero condition is pairwise singularity of all $R_i$. Indeed if $A=\max_{i<j}\int\min(f_i,f_j)\,d\mu>0$, the corresponding product overlap is at least $A^n$ by multiplying the minima, and dual weights $1/2,1/2$ imply $E\ge A^n/2$. If $A=0$, the finite collection of positive-density supports can be made disjoint by removing null intersections and one observation suffices. Exact comparison to zero here must be counted as extra oracle access. Without it absolute error evaluation remains possible. No fixed bit budget in $n,M$ is asserted for arbitrary nonzero $E$.

### T1-F. Pair proposal passed to T2

For nonnegative $a_i$ define $H_2=\sum_{i<j}\min(a_i,a_j)$, $G_v=\sum_i v_i a_i-\|(v_i a_i)\|_p$. Sorting $a_i$ in descending order gives $H_2=\sum_{j\ge2}(j-1)a_{(j)}$, between $\sum_i a_i-\max_i a_i$ and $(M-1)$ times that quantity. Since each $v_i\le1$, dropping the term at the largest $a_i$ gives $G_v\le H_2$. Applying T1-B pointwise at uniform weights and using $1-\sqrt z\ge(1-z)/2$ gives $G_{\rm unif}\ge H_2/(2M(M-1))$. Both inequalities include the all-zero vector. These estimates motivate sampling proportional to pair overlaps for relative accuracy. The cost and admissibility of a randomized implementation are separate questions in [T2](T2_coord_01.md).

## Tightness and cost

| Test | Full mixture compared with $E$ | Proposed bound compared with the mixture and $E$ | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite guarantee | $1-\sqrt S\le B\le E$ conditional on F1 | $1-(1-B)^{1-1/p}\le T_p\le1-(1-B)^2$ and $1-\sqrt S\le T_p\le E$ | T1-A, T1-B |
| Error exponent | Exponential and linear have the same lower and upper limits as $E$, including zero errors by F1. | Both paths match $B,E$ in both limits. | T1-B |
| Success exponent | Exponential lower and upper limits are between half and all of the corresponding true values. Both limits can equal half. Linear lower and upper limits are zero. | Exponential matches $S$ in both limits, so can differ from $B$ by T1-C. Linear all zero. | T1-B, T1-C |
| Both sets of rates | Each set coincides pointwise with that for $E$ on each growth law by F1. | Same two sets for exponential, same two sets for linear, including every boundary point in the respective set. | T1-B. Classification of the sets and critical values is in E1 and L1. |

| Quantity | General $n,M$ | $M_n=\lceil\exp(n\gamma)\rceil$ | $M_n=\lceil n\gamma\rceil$ |
| --- | --- | --- | --- |
| Formula size and law inputs | $O(M)$ analytic operations, one parameterized transform on $M+1$ variables. A continuum of frequencies, two $M$-dimensional integrations. | $O(e^{n\gamma})$ terms and dimensions | $O_\gamma(n)$ terms and dimensions |
| Free parameters and constraints | $M$ weights, scalar $d$, $M+3$ constraints | $O(e^{n\gamma})$ | $O_\gamma(n)$ |
| Dense algorithm at absolute $\tau$ | $L$ queries, work and memory bounded by $\exp(O(M\log C))$, $b=O((n+M)\log C)$ | Queries, work and memory at most $\exp(O_\gamma(e^{n\gamma}(n+\log(1/\tau))))$, $b=O_\gamma(e^{n\gamma}(n+\log(1/\tau)))$ | At most $\exp(O_\gamma(n\log(n/\tau)))$, $b=O_\gamma(n\log(n/\tau))$ |

## Impossibility and recovery

T1-C challenges only methods bounded above by $B$ on its witness. Even the full original optimization fails the exponential success test there. T1-A enlarges the auxiliary laws and recovers the success exponent in the mathematical comparison. T1-E gives an upper cost estimate for one deterministic method. It supplies no lower bound on methods with different access or algorithms.

## Independent audit

Pending assignment by the coordinator. Author's source check found the fixed-weight Arimoto norm and the corresponding maximum-probability relation in [Sason and Verdú, equations (15), (21), (165), Theorem 11 and equation (177)](https://arxiv.org/pdf/1701.01974). Their fixed-prior comparison includes a sharper piecewise-linear bound. The minimax statement here follows from direct norm inequalities and F1. The Fourier step uses the [Fourier inversion formula for Schwartz functions](https://www2.math.upenn.edu/~gressman/analysis/14-inversion.html) with the angular-frequency normalization. Priority of the optimized auxiliary comparison, full-mixture witness and cost results remains unreviewed. No numerical experiments are asserted.

## Formal verification

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| T1-B, scalar and fixed-weight bounds | [interpolation, dimension_factor, success_margin and integral_interpolation](../../Statement/PowerScalar.lean) are the exact types over real orders and nonnegative vectors. | `5ee070554f5da2603672310ff9d0363f19088ed2c74dc0f4571175c5941b031a`, `Statement.PowerScalar`, `MinimaxTesting.Power` namespace | Local log below | Initial compiler check exit 0. Audit and replay pending. | Pending |
| T1-B, finite bounds | [powerIntegral_bounds, powerConverse_bounds and powerConverse_finite](../../Statement/PowerFinite.lean) give the exact theorem types. They apply to every frozen `Experiment`, arbitrary universe, and probability measure dominating all individual laws. | Same revision, `Statement.PowerFinite`, `MinimaxTesting.Experiment` namespace | Local log below | Initial compiler check exit 0. Audit and replay pending. | Pending |
| T1-A, B (exponents), C, C2, D, E, F | No full formal declarations yet. | Pending | Pending | Pending | Pending |

Author's local compiler log using the pinned Lean version 4.37.0-rc1, aarch64-unknown-linux-gnu, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. The setup here is the coordinator's local environment. The commands below produced no output and exited with status 0 separately on source now at `5ee0705`.

```sh
source .lake/env.sh
export LEAN_PATH=$(cat .lake/leanpath) LEAN_NUM_THREADS=1
flock .lake/lean.lock lean Statement/PowerScalar.lean
flock .lake/lean.lock lean Statement/PowerScalar.lean -o .lake/build/lib/lean/Statement/PowerScalar.olean
flock .lake/lean.lock lean Statement/PowerFinite.lean
```

Required formal replication commands for an independent checker on the recorded revision are below. None is claimed as run here. A successful run for the last theorem checks every dependency it uses. Independent review must also check the scope of every cited declaration.

```sh
for name in interpolation dimension_factor success_margin integral_interpolation
do
  bash scripts/verify.sh theorem Statement.PowerScalar "MinimaxTesting.Power.$name"
done
for name in powerIntegral_bounds powerConverse_bounds powerConverse_finite
do
  bash scripts/verify.sh theorem Statement.PowerFinite "MinimaxTesting.Experiment.$name"
done
```

## Outcome

Open. The power norm has a route to the four mathematical tests. The number of analytic expressions and dimensions in T1-D is polynomial in $M$, but depends on a whole characteristic function. T1-E is expensive and its input precision can be arbitrarily high. The next work is independent scrutiny and replay, [T3](T3_construct_02.md) on formalizing the transform, and comparison of the randomized pair method in T2 against the access restrictions. No manuscript or completion claim is warranted.

