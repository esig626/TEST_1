# T3_construct_02 · Mixed moments on one observation

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T3_construct_02 (T3) |
| Agent and date claimed | construct, 2026-12-21 |
| Starting revision | `5ee070554f5da2603672310ff9d0363f19088ed2c74dc0f4571175c5941b031a`. Claim published in `256d160`. |
| Exact question and method | Can one formalize a single-observation transform of the integrated power norm for all frozen experiments using mixed monomial moments and uniform polynomial approximation on a compact box? Include degree, coefficient precision, deterministic evaluation and analytical-size limitations. |
| Dependencies and their verification status | FormalDual, FormalAccuracy, FormalConverse, PowerFinite and product integration. The final argument uses explicit polynomials in place of the initially proposed Stone–Weierstrass approximation. Independent review and verification pending. |

Fix the entire arbitrary array $E_{n,M}$ and select $M=\lceil\exp(n\gamma)\rceil$ or $M=\lceil n\gamma\rceil\ge2$ along each path, for every $\gamma>0$. No comparisons across array entries are assumed. Write $E=e_n^\star$, $S=1-E$ and $B$ for the full optimized mixture.

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| T3-A | For integers $p\ge1$ the iterates below increase from zero to $z^{1/p}$ for every $z\in[0,1]$. | sketch | `PowerRoot.lean` | Real powers and monotone limits |
| T3-B | For arbitrary probability $\mu$ and every vector of measurable functions $f_i:X\to[0,1]$, weights $w$, and integers $p\ge1,n\ge1$, the one-observation scalar moment formula below gives the integrated power norm. | sketch | `PowerMoments.lean` | T3-A, product integration, dominated convergence |
| T3-C | For every frozen experiment and arbitrary probability $\mu$, the double limit below equals the integrated power objective for each $w$ and each positive integer $p$. For $\mu$ dominating all $R_i$ and $p=M+2$ the transformed bound satisfies all finite inequalities displayed below against both $E$ and $B$. | sketch | `PowerTransform.lean` | T3-B, T1-B, FormalDual, FormalAccuracy, FormalConverse |
| T3-D | At dyadic tolerance $\tau=2^{-r}$, integer $r\ge2$, the deterministic algorithm below approximates the optimized value in absolute error at most $\tau$, given the stated oracle. | sketch | Explicit error and bit analysis below | T3-A through C. Cost estimate not formalized. |
| T3-E | The four asymptotic comparisons below hold on every allowed array along both growth laws. | sketch | T3-C and the transfer argument in [T1](T1_construct_01.md) | T3-C. See the coordinator's [exponent module](../../Statement/Exponents.lean). |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `256d160` | Start with uniform polynomial approximation of the continuous objective on bounded density vectors. | Reduce to approximating one scalar root. | The local prepared Mathlib cache did not include `Topology.ContinuousMap.Weierstrass`. | Explicit polynomial iterates give both the limit and a direct error estimate. |
| 2026-12-21, `6e6e034` | Check root convergence, factor every polynomial moment over the coordinates, remove truncation by dominated convergence, compare with $E$ and $B$. | Lean compiler exit 0 after fixes. | An initial rewrite under function application failed, and the full dominated convergence module was uncached. | Explicit function arguments and the available set-to-function dominated convergence theorem suffice. |
| 2026-12-21, `889f4f5` | Count degree, coefficients, moment inputs and precision. | Exact reconstruction, infinite analytic expansion. | Evaluation is expensive even with repeated monomials grouped. | This is an upper cost estimate for one route. No universal lower bound follows. |

### T3-A. Root approximation

Set $P_0(z)=0$ and $P_{k+1}(z)=P_k(z)+(z-P_k(z)^p)/p$. For $r_z=z^{1/p}$ and $0\le x\le r_z\le1$,
$0\le z-x^p\le p(r_z-x)$ by the finite geometric sum identity. Thus the iterates are increasing and bounded by $r_z$. Their limit $u$ must satisfy $u^p=z$ by continuity, so $u=r_z$. The Lean proof covers the endpoints $z=0,1$.

### T3-B. Factorization into individual-observation moments

Given $f_i\in[0,1]$ as in T3-B define

$$L_j(f,w)=\sum_{c:\{1,\ldots,j\}\to\{1,\ldots,M\}}
\left(\prod_{l=1}^j w_{c_l}^p\right)
\left(\int_X\prod_{l=1}^j f_{c_l}(x)^p\,d\mu(x)\right)^n.$$

The empty word contributes one. For a polynomial $P$ put $L(P,f,w)=\sum_{j=0}^{\deg P}[z^j]P\,L_j(f,w)$, treating the zero polynomial as a single zero term. These formulas use only one-observation integrals. In the proof only, for independent $X_a\sim\mu$ put $Z=\sum_i(w_i\prod_{a=1}^n f_i(X_a))^p$. The sum of weights equals one, giving $0\le Z\le1$. Expanding $Z^j$ and factoring the expectation across sample coordinates gives $L_j(f,w)=\mathbb E Z^j$, hence $L(P,f,w)=\mathbb E P(Z)$. Dominated convergence applied to $P_k(Z)$ gives the integrated power norm $\mathbb E Z^{1/p}$.

### T3-C. Removing the density bound

For a dominating probability $\mu$, use $a_i=(dR_i/d\mu)$ in the frozen real-valued convention. The representation identity also holds for the frozen derivative and product functions at arbitrary $\mu$, where a risk interpretation need not hold. For integers $b\ge0$ take $C=b+1$ and $f_i^{[b]}(x)=\min(a_i(x),C)/C$. Define

$$F_p(w)=\lim_{b\to\infty} C^n\lim_{k\to\infty}L(P_k,f^{[b]},w),
\qquad T=1-\inf_w F_{M+2}(w).$$

The powers of $C$ cancel the normalization. At each sample, since there are finitely many densities and coordinates, sufficiently large $b$ leaves all its factors untouched. The integrand after rescaling is bounded by $M^{1/p}\sum_i w_i\prod_a a_i(X_a)$ by pointwise interpolation. This is integrable by product integration. Dominated convergence proves $F_p(w)$ equals the integrated norm from [T1](T1_construct_01.md). The two applications of `limUnder` in Lean are each justified by a convergence proof.

The transformed converse has the following guarantees for every $\mu$ dominating all the individual laws, with $w$ unrestricted throughout the simplex.

$$T\in[0,1],\quad 1-\sqrt S+\sqrt S E/4\le T\le E,\quad
1-T\le2S,\quad 1-\sqrt{1-B}\le T\le1-(1-B)^2.$$

The proof uses the full mixture inequalities without restricting its optimization. The intermediate identification in T1-A with the fixed-order converse over all common auxiliaries is an additional unverified argument. The Lean comparison does not depend on that identification.

### T3-D. Precision and deterministic cost

Use $\mu=M^{-1}\sum_iR_i$. Then $a_i\le M$ almost everywhere since $R_i\le M\mu$. Thus $C=M$ works without any clipping error, and computing the defining limit over all $b$ is unnecessary for this choice. The proof of this cost simplification is informal. The transform identity in T3-C allows unbounded derivatives.

Take $p=M+2$ and $r_z$ as in T3-A. For $k\ge1$ let $e_k=r_z-P_k(z)$. Each of the first $k$ increments is at least $e_k^p/p$, because $(x+y)^p\ge x^p+y^p$ for nonnegative $x,y$ and $e_j\ge e_k$ for $j\le k$. Since $P_k(z)\le1$, $e_k\le(p/k)^{1/p}$. Use

$$k=\lceil p(4M^n/\tau)^p\rceil,\qquad D=p^{k-1}.$$

Then the error after multiplying by $M^n$ is at most $\tau/4$. $P_1$ has degree one and each subsequent degree is multiplied by $p$, with nonzero leading coefficient. Thus $D$ is the degree at stage $k$. This crude rate is sufficient to count a concrete algorithm.

Let $d_k=(p^k-1)/(p-1)\le2D$. Coefficients of $P_k$ have common denominator dividing $p^{d_k}$ because the denominator exponent obeys $d_{k+1}=p d_k+1$, $d_0=0$. If $A_k$ denotes the sum of absolute coefficients, $\max(1,A_{k+1})\le 3\max(1,A_k)^p$ by the recurrence and convolution of coefficients, so $A_k\le3^{d_k}$. Thus rational coefficient preparation by dense polynomial multiplication has polynomial bit complexity in $D,p$. The coefficients may be large and signed.

Assume an oracle returning values within $2^{-s}$, clamped to $[0,1]$ and represented by dyadics with $s$ fractional bits, for each one-observation integral of a mixed monomial. Include the preparation of $\mu$ and its densities in the oracle cost, which is unconstrained for arbitrary measures. Computing under individual $R_i$ separately can require $M$ calls per monomial and averaging. Distinct monomials correspond to count vectors $\alpha\in\mathbb N^M$ of total degree $|\alpha|\le D$, with integrand $\prod_i(f_i^{[M-1]})^{p\alpha_i}$. Group equal terms using exact multinomial coefficients. The number of calls falls from the unfolded $\sum_{j=0}^D M^j$ to $H=\binom{D+M}{M}$. The $n$th power of an oracle output on $[0,1]$ has perturbation at most $n2^{-s}$. The total weight of the words of length $j$ equals $(\sum_i w_i^p)^j\le1$. Thus choosing

$$s=\left\lceil\log_2(4nM^n/\tau)\right\rceil+4D$$

keeps the scaled error below $\tau/4$ since $3^{d_k}\le 2^{4D}$. This accounts for cancellation.

Evaluate weights on the simplex grid of denominator $N=\lceil8M/\tau\rceil$. At most $W=(N+1)^M$ candidates suffice. The exact integrated norm is 1-Lipschitz in $\ell_1$ in $w$, by the norm triangle inequality and the individual unit masses. Rounding down and distributing remaining grid units costs $\ell_1$ error at most $2M/N$, hence at most $\tau/4$. Uniform value errors transfer through taking the minimum. All subsequent arithmetic can be exact with common denominator dividing $N^{pD}p^{2D}2^{ns}$. Factorials through $D$ and all intermediate sums require only polynomially many bits in $D,n,M,r$. Rounding the final output to within $\tau/4$ gives the stated total tolerance. The grouped algorithm uses $H$ integrals, $\operatorname{poly}(D,n,M,r)WH$ bit operations outside their cost and $\operatorname{poly}(D,n,M,r)H$ bits of storage with streamed grid candidates.

To retain all tests with an approximate output $t$, use $\max(0,t-\tau)$ and the stopping criterion and zero condition in [T1-E](T1_construct_01.md#t1-e-explicit-deterministic-evaluation-and-precision). In particular $\tau\le E/(16M)$ suffices when $E>0$. Exact zero recognition needs extra information. Arbitrary positive $E$ can require arbitrarily many bits. The dense log histogram in T1-E evaluates the same integrated norm far more economically at absolute tolerance, while still missing polynomial work in $M$. T2 treats a randomized alternative.

## Tightness and cost

| Test | Full mixture compared with $E$ | Proposed bound compared with the mixture and $E$ | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite sample guarantee for all $n,M$ | $1-\sqrt S\le B\le E$ by F1 | T3-C, including explicit extra margin and direct comparison to $B$ | Pending independent review and replay |
| Error exponent | For exponential and linear growth both lower and upper limits agree with those of $E$. | $T$ agrees with $E,B$ on both paths and both limits, including exact zeros. | T3-E by T3-C and the factor-two logarithm argument in T1-B |
| Success exponent | Exponential can lose a factor two as in T1-C, T1-C2. Linear has both limits zero. | Exponential and linear, $T$ agrees with $E$ in both lower and upper limits. | $S\le1-T\le2S$ in T3-C |
| Both endpoint rate sets | Both sets match $E$ at every $\gamma>0$ in each regime. | Same conclusion for $T$, including every boundary point. | T3-E. Critical-rate classification is separate in E1 and L1. |

Write $J=p(n\log M+r)$, $J_{\exp}=e^{n\gamma}(n^2+r)$ and $J_{\rm lin}=n(n\log n+r)$ for large $n$. The degree is $\exp(\exp(\Theta(J)))$. The grouped work bound has the same double-exponential form in $J$, by $H\le(D+1)^M$ and $\log W=O(M(\log M+r))$. The raw word count at this truncation would be exponential in $D\log M$. No structural reduction of the number of labels is assumed.

| Quantity | General $n,M$ | $M_n=\lceil\exp(n\gamma)\rceil$ | $M_n=\lceil n\gamma\rceil$ |
| --- | --- | --- | --- |
| Formula size and individual observation integrals | Countably many terms in the exact limit, $H$ distinct monomials at the chosen truncation. | Infinite exact expansion, $H\le\exp(\exp(O_\gamma(J_{\exp})))$ at tolerance | Infinite exact expansion, $H\le\exp(\exp(O_\gamma(J_{\rm lin})))$ at tolerance |
| Free parameters, constraints and dimensions | $M$ weights with $M+1$ constraints. Two integer limits. Grouped monomial indices have dimension $M$, word indices unbounded. | $O(e^{n\gamma})$ weights and constraints | $O_\gamma(n)$ weights and constraints |
| Total work, precision and memory at fixed $r$ or variable $r$ | $s$ bits per input, grouped work and memory each at most $\exp(\exp(O(J)))$ outside oracle cost | All three bounded above by $\exp(\exp(O_\gamma(J_{\exp})))$ | All three bounded above by $\exp(\exp(O_\gamma(J_{\rm lin})))$ |

## Impossibility and recovery

The moment representation does not meet the analytical term count or polynomial evaluation target. No conclusion follows about other transforms or oracle models. In particular, this reconstruction uses joint monomials from all label densities.

## Independent audit

Pending. The proof directly derives the root approximation, the moment factorization and the double limit. The [T1 author source check](T1_construct_01.md#independent-audit) concerns the power comparison. An independent reviewer should check both `limUnder` applications, the exponent transfer, the finite truncation estimate and the cost of grouping words.

## Formal verification

The revision below is `889f4f5217aaad585e1ac6ad44a67bce70a6df22101d689e24383fbc46ac89b5`. The linked declarations are the exact Lean theorem types. Compilation alone leaves every result at `sketch`.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| T3-A | [Root recurrence, bounds, convergence](../../Statement/PowerRoot.lean) | `889f4f5`, `Statement.PowerRoot`, `MinimaxTesting.Power.rootPoly_step`, `rootPoly_bounds`, `rootPoly_tendsto` | Below | Compiler exit 0. Replay pending. | Pending |
| T3-B | [Bounded law transform](../../Statement/PowerMoments.lean) | `889f4f5`, `Statement.PowerMoments`, `MinimaxTesting.Power.powerSum_unit`, `measurable_powerSum`, `letterMoment_eq`, `letterPolynomial_eq`, `letterRoot_eq` | Below | Compiler exit 0. Replay pending. | Pending |
| T3-C | [Exact transform and comparison](../../Statement/PowerTransform.lean) | `889f4f5`, `Statement.PowerTransform`, `MinimaxTesting.Power.norm_scale`, `MinimaxTesting.Experiment.transformedPower_eq`, `transformedConverse_eq`, `transformedConverse_bounds` | Below | Compiler exit 0. Replay pending. | Pending |
| T3-D | No formal declaration | Pending | Pending | Pending | Pending |
| T3-E | See [Exponents](../../Statement/Exponents.lean) and coordinator's record. | Downstream of T3-C | Pending | Pending | Pending |

The following local compiler commands each exited with status 0 and no output after corrections. Lean version 4.37.0-rc1, platform aarch64-unknown-linux-gnu, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.

```sh
source .lake/env.sh
export LEAN_PATH=$(cat .lake/leanpath) LEAN_NUM_THREADS=1
flock .lake/lean.lock lean Statement/PowerRoot.lean -o .lake/build/lib/lean/Statement/PowerRoot.olean
flock .lake/lean.lock lean Statement/PowerMoments.lean -o .lake/build/lib/lean/Statement/PowerMoments.olean
flock .lake/lean.lock lean Statement/PowerTransform.lean -o .lake/build/lib/lean/Statement/PowerTransform.olean
```

Independent verification command for the main theorem including transitive dependencies follows. Run the same theorem check with the corresponding module and declaration for each separately cited lemma. Neither the axiom list nor either kernel replay is certified here.

```sh
bash scripts/verify.sh theorem Statement.PowerTransform MinimaxTesting.Experiment.transformedConverse_bounds
```

## Outcome

Open. The transform uses only one-observation integrals at the cost of an infinite expansion. Follow up on independent audit and replay, compare the [T1](T1_construct_01.md) Fourier formula and [T2](T2_coord_01.md) sampling approach under their respective access models, and address the analytical size and precision gaps. No general computational obstruction follows from this record.
