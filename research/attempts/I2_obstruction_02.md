# I2 recovery investigation, attempt 02

[Board](../BOARD.md) · [Preceding obstruction](I1_obstruction_01.md) · Claim published at `193cfa1`.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I2_obstruction_02, I2 |
| Agent and date claimed | obstruction, 2026-12-21 |
| Starting revision | `cf90f81c3ca68f822879a3a3eb615e2909c432b6aa291b856aea5c07c8ecbf0b` |
| Exact question and method | Recover linear test 2 and partial exponential comparison by controlled Chernoff tilting. Cover endpoint optima, singular laws and finite precision on arbitrary triangular arrays. |
| Dependencies and their verification status | Frozen definitions. I1.2 pairwise inequalities are unverified sketches. Dependence on F1 only to compare to the mixture. |

## Claims

The entire discussion is a **sketch** pending independent review and kernel checks. Fix an arbitrary array of the frozen experiments indexed by n ≥ 1 and M ≥ 2, with no changes to that array when varying gamma. Write $e=e_n^\star$, B for the full mixture converse and $g_n=\log(M-1)/n$. Bounds below use the individual laws, including coincident and mutually singular cases.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I2.1 | At every n,M the single-observation coefficient C below yields $0\le T(C)\le e/2$ and $e\le\min(1-1/M,(M-1)C^n)$. | sketch | Clipped tilt and affinity inequalities | [I1.2](I1_obstruction_01.md) pairwise overlap inequalities |
| I2.2 | For either lower or upper limits of error exponents, the gap between T and e lies between zero and the limit of $g_n$ in the extended sense below. Both endpoints are sharp. | sketch | Subsequence argument and matched binary restrictions | I2.1 and [I1.2](I1_obstruction_01.md) |
| I2.3 | With a certified scalar integral oracle at absolute error $O((n+1)^{-6})$, $O(M^2\log(n+1))$ calls suffice to get the same exponent statements and the same zero-limit criterion for T. | sketch | Noisy convex minimisation | I2.1 and I2.2 |

## I2.1. Uniform tilted lower bound

For each pair, let p,q be densities with respect to their mean measure $\mu$. Define
$$Z(s)=\int p^{1-s}q^s\,d\mu,\quad 0<s<1,\qquad C=\max_{i<j}\inf_{0<s<1} Z_{ij}(s).$$
There is no likelihood ratio evaluated outside the common positive support. By weighted arithmetic-geometric means $0\le Z\le1$. Set $m=\lceil n^{1/4}\rceil$. For $0<x\le1$ put
$$T(x)=\max\{x^{2n}/8,\ x^n 2^{-2-\lceil48n/(mx)\rceil}\},\qquad T(0)=0.$$
This increasing function is a partial lower bound. Its second term addresses the exponent. The first keeps the bound positive when $C^n$ stays away from zero.

Let $h_{ij}$ be the product overlap integral and h its maximum as in I1.2, used **only in the proof**. Pointwise $\min(a,b)\le a^{1-s}b^s$ implies $h\le C^n$. For a pair achieving C its product Hellinger affinity is $Z(1/2)^n\ge C^n$. Cauchy-Schwarz on the square roots of pointwise minimum and maximum of the product densities gives $C^{2n}\le h_{ij}(2-h_{ij})\le2h$. In particular $h/4\ge C^{2n}/8$. If $C=0$ then $e=0$.

For positive C fix this same pair. Let $\delta=1/(4m)$ and minimise Z on $[\delta,1-\delta]$, attaining $A\ge C$ at s. On the common support use the tilted probability with density $p^{1-s}q^s/A$ and $L=\log(q/p)$. Write $u=\mathbb E L$. The derivative is $Z'(s)=Au$. For $L\ge0$ the unnormalised tilted density is $q\exp(-(1-s)L)$ and for $L<0$ it is $p\exp(-s|L|)$. These expressions give integrable domination for derivatives on compact subintervals of $(0,1)$ and
$$\mathbb E L^2\le 2/(A\delta^2)$$
by $z^2 e^{-z}\le1$ for $z\ge0$. At an interior minimum $u=0$. At $s=\delta$, $u\ge0$ and $u\le1/((1-\delta)A)$ by bounding the positive part using $ze^{-z}\le1$. At $s=1-\delta$ the opposite signs give the same bound on $|u|$.

Let $W$ be the sum of n independent tilted copies of L and $f(w)=\max(sw,-(1-s)w)$. Changing measure on the common support gives
$$h_{ij}=A^n\mathbb E\exp(-f(W)).$$
Outside that support the product minimum vanishes. Since f is 1-Lipschitz,
$$\mathbb E f(W)\le f(nu)+\sqrt{\mathrm{Var}(W)}
\le \frac{n\delta}{(1-\delta)A}+\frac{\sqrt{2n/A}}{\delta}
\le\frac{24n}{m C}.$$
Indeed $m^2\le4\sqrt n$, $A\ge C$ and $A\le1$. The small endpoint coefficient in $f(nu)$ is essential. Jensen's inequality and $2\log 2\ge1$ give
$$h\ge C^n\exp(-24n/(mC))\ge C^n2^{-\lceil48n/(mC)\rceil}.$$
Together with $h/2\le e\le(M-1)h$ and uniform guessing, this establishes the proposed finite comparison in I2.1. Under F1, $T(C)\le e/2\le B\le e$. This substitutes pairwise information for the original optimisation. It does not remove or fix any orders, directions or weights in the benchmark.

## I2.2. Limiting statements and sharpness

Write $r(x)=-\log(x)/n$ including $r(0)=+\infty$ and $c_n=-\log C$. For positive C,
$$\max(0,c_n-g_n)\le r(e)\le r(T(C))\le c_n+(3/n+48/(mC))\log2.$$
Also $r(T(C))\ge c_n$. Along any subsequence on which $c_n$ remains bounded, the correction on the right tends to zero. Where $c_n\to+\infty$ all three exponents tend to infinity under either growth law by the lower bound and boundedness of $g_n$, including exact zero cases. Extracting subsequences in the compact extended half-line, for each $\mathcal L\in\{\liminf,\limsup\}$ and $g=\lim g_n$,
$$\max(0,\mathcal L c_n-g)\le\mathcal L r(e)\le\mathcal L r(T(C))=\mathcal L c_n.$$
In particular the error exponents agree at every linear rate. For exponential rates $g=\gamma$, and this interval is sharp even given all binary experiments.

To see sharpness, fix $a>0$ and $q=\exp(-a)$. Use the two subset constructions in I1.2 with a latent variable of law $(1-q)\delta_0+q\delta_1$ on A and $\delta_q$ on D. Binary restrictions agree and $Z(s)=q$ for every pair and s, since common support has equal densities and mass q. Put $u=q^n$. On A, $e=(1-1/M)u$. On D, $1-e=f_M(u)$ as defined in I1.2. In fact
$$\tfrac12(1-(1-u)^{M-1})\le e_D\le\min(1,(M-1)u)$$
because any surviving rival implies at least one half conditional error on uniform guessing within the intersection. The lower bound is at least $(1-e^{-1})\min(1,(M-1)u)/2$ by concavity on $[0,1]$. The exponential error exponents are respectively a and $\max(0,a-\gamma)$, attaining both endpoints. In particular no better interval based only on binary testing information holds uniformly. Also no positive constant fraction of e is guaranteed by T, by taking $0<a<\gamma$ on D. Even at fixed n and M the ratio tends to zero on A as q decreases to zero.

**Tests 3 and 4.** Since $0\le T(C)\le1/4$, both its success exponents are zero and the strong set is empty. For the true risk, linear success exponents are zero by uniform guessing. At every exponential rate they can equal $\gamma$ on identical laws, giving maximal discrepancy. The reliable set for T is exactly the rates with $C^n\to0$ by the two explicit terms. This is necessary for $e\to0$ while $(M-1)C^n\to0$ is sufficient. At exponential rates on D the reliable set is $(0,a)$, the strong set $(a,\infty)$, and at a the success tends to $1-e^{-1}$ by the explicit formula. On A every positive rate is reliable. T tends to zero at every positive rate on both. To witness analogous failure at all linear rates use the fixed array $q=(n+1)^{-1/(2n)}$ on D, so $u\to0$ but $Mu\to\infty$. Then $e\to1$ while $T\to0$. Identical laws show failure to detect strong limits in both regimes.

**Finite sample use.** For fixed n,M let $U=\min(1-1/M,(M-1)C^n)$ and $V=2T(C)$. Necessarily $V\le\varepsilon$ for reliability and $U\ge1-\varepsilon$ for strong error. Respectively $U\le\varepsilon$ and $V\ge1-\varepsilon$ suffice. At $C>0$ the ratio $U/V$ is bounded above by $(M-1)2^{1+\lceil48n/(m C)\rceil}$, which can be large. At $C=0$ both sides are zero. The strong sufficiency check is vacuous for $\varepsilon<1/2$ and these tests do not settle sample complexity. Each inequality selects its own set of n after either substitution, without monotonicity or an inference from first membership to eventual membership.

## I2.3. Precision and implementation

For clarity the approximation here is a second valid bound $T(x)$ for a certified $0\le x\le C$. It need not distinguish an exactly singular pair from a sufficiently small overlap. Put $b=\lceil\log_2(n+1)\rceil$, $D=2^b$. Assume an integral oracle giving dyadic answers within $\eta=D^{-6}$ of Z with denominator $D^6$ for requested dyadic s. Its internal law access, preparation, computing time and memory are separate. Arbitrary measures need not supply an effective implementation.

Z is convex in s, with endpoint limits at most one by domination by $p+q$. Restricting to $[D^{-2},1-D^{-2}]$ increases its infimum by at most $D^{-2}$. Indeed a point left of the interval can be interpolated with the right endpoint 1 to reach the left boundary with coefficient at most $D^{-2}$ on 1. Use the reverse interpolation on the other side. The derivative on the interval has magnitude at most $2D^2$ by the first-moment estimate in I2.1, integrating each sign separately before normalisation.

At each of $16b$ steps compare approximate values at the quarter and three-quarter points. Discard the right quarter if the first is smaller or tied, otherwise discard the left quarter. If a minimiser was discarded, convexity bounds the loss by $\eta$. Indeed the true difference between the two values in the wrong direction is at most $2\eta$, and the extrapolated distance is at most half their separation. After these steps the width is at most $(3/4)^{16b}\le D^{-6}$. The final midpoint oracle answer y satisfies
$$\inf Z-\eta\le y\le\inf Z+D^{-2}+(16b+1)\eta+2D^{-4}\le\inf Z+4D^{-2}.$$
Use $x=\max(0,\max_{i<j}y_{ij}-4D^{-2})$. Then $0\le C-x\le5D^{-2}$. Thus $T(x)\le T(C)$, and when $c_n$ remains bounded the log discrepancy between x and C tends to zero. Where $c_n\to\infty$ the lower bound on $r(T(x))$ suffices even if x vanishes. This reproduces I2.2. Moreover $0\le C^n-x^n\le5nD^{-2}\to0$ so the reliable set of T is unchanged. For a certified upper risk one can replace C in U by $\min(1,x+5D^{-2})$.

| Cost model | General n,M | Exponential | Linear |
| --- | --- | --- | --- |
| Analytical expression | $\binom M2$ one-observation integrals as functions of one parameter, each with one interval and two inequalities, plus a finite maximum and scalar powers. No auxiliary functions on product space. | $O(\exp(2n\gamma))$ | $O(n^2)$ |
| Oracle calls | $(32b+1)\binom M2$, each with $O(b)$-bit parameter and answer | $O(\exp(2n\gamma)b)$ | $O(n^2 b)$ |
| Additional bit work | $O(M^2 b(b+\log M)+n^2 b^2)$ via streaming dyadic comparisons, repeated integer multiplication by the numerator of x and ordinary division. | $O(\exp(2n\gamma)bn+n^2 b^2)$ | $O(n^2 b^2)$ |
| Working bits apart from the oracle | $O(nb+\log M)$ including output | $O(nb)$ | $O(nb)$ |

The dyadic output is stored by numerator and binary exponent. The ceiling exponent may be large, but for $x>0$, $x\ge D^{-6}$, so its bit length is $O(b)$. Compare dyadics by leading bit position before aligning significands. All oracle preparation and calls must be charged in a total implementation. No analytic claim of finitely many **scalar values** independent of n is made, only a finite number of parameterised integrals. The number of numerical queries grows logarithmically with n.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `193cfa1` | Apply usual interior zero-drift Chernoff argument | Insufficient for triangular arrays | Tilt may minimise at the boundary and variance is not uniformly bounded | Clip away from both endpoints and keep the drift sign in I2.1 |
| 2026-12-21, `193cfa1` | Keep only the exponent correction | Would tend to zero even on identical laws | No useful zero-limit implication from a uniformly vanishing converse | Add the affinity term in T |
| 2026-12-21, `193cfa1` | Compute coefficient by noisy convex minimisation | Logarithmic scalar calls per pair | Still insufficient for exponential test 2 or either full rate-set test | I2.2 sharpness examples quantify the loss |

## Independent audit and verification

Pending. For literature comparison see [Zhou and Li, Theorem 2.1, Corollary 1 and equation (11)](https://arxiv.org/pdf/1812.11269). Their sharp estimate involves moment and variance assumptions and their i.i.d. corollary fixes the underlying pair. The present argument only seeks logarithmic accuracy uniformly across changing and possibly singular pairs. No novelty claim or numerical evidence.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I2.1–I2.3 | None yet. Mathematical assertions above. | No Lean declaration | Pending separate modules importing Statement and `bash scripts/verify.sh theorem MODULE DECLARATION` | No run | Pending |

## Outcome

Partial conditional recovery only. Full accuracy, exponential success and error exponents, both rate sets and general sample complexity remain open for richer methods. The next check is independent derivation of the clipped tilt, numerical interval loss and sharpness witnesses. No polynomial total cost follows without a law access model implementing the scalar integrals.
