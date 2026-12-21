# T4_construct_03 · Fourier inversion of the power comparison

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T4_construct_03 (T4) |
| Agent and date claimed | construct, 2026-12-21 |
| Starting revision | `9b2858b130bf7565dec96164e43e0b3514cb2f93500fb238ffcfe9a067e3dc67`. Published in `efe6f6a`. |
| Exact question and method | Can a finite-dimensional Fourier transform with Gaussian damping or a related approximate identity represent the power norm for every experiment in Lean? Count the continuum of law queries and evaluation cost. |
| Dependencies and their verification status | PowerFinite, Formal, PowerTransform and Schwartz-space inversion in pinned Mathlib. The coordinator recorded F1 verification at `0f19645`. T4 and the numerical arguments still require independent review and verification. |

Use the entire arbitrary array of frozen experiments indexed by $n,M$. Keep the array fixed when varying $\gamma>0$ and take each of the paths $M=\lceil\exp(n\gamma)\rceil$, $M=\lceil n\gamma\rceil\ge2$. Write $E=e_n^\star$, $S=1-E$ and $B$ for the full optimized mixture. Logarithms are natural unless a base is shown.

## Claims

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| T4-A | Under an arbitrary probability measure on any measurable space, the expectation of a compactly supported smooth function on $\mathbb R^M$ applied to a sum of $n$ independent copies of a measurable vector equals the frequency integral below. | proved | [PowerFourier](../../Statement/PowerFourier.lean) | Schwartz inversion, product integration, Fubini |
| T4-B | For every frozen experiment, probability $\mu$ and weight vector $w$, the Fourier formula equals the integrated power norm at $p=M+2$, evaluated with the frozen derivatives. For every dominating $\mu$ the optimized expression satisfies the displayed finite comparisons with $E$ and $B$. | proved | [PowerFourierTransform](../../Statement/PowerFourierTransform.lean) | T4-A, T1-B and T3-C |
| T4-C | At $\tau=2^{-a}$ for integer $a\ge2$, the frequency grid algorithm below returns an absolute $\tau$ approximation for all frozen experiments given the specified one-observation oracle. | sketch | Direct discretization and cost estimates below | T4-B, unverified numerical inequalities and arithmetic bounds |
| T4-D | Both exponent pairs and both endpoint-rate sets for the transformed quantity agree with those for $E$ along both growth laws, including exact zeros and oscillating sequences. | proved | T4-B and [T1-B](T1_construct_01.md#t1-b-norm-interpolation-and-the-four-tests) | T4-B and transfer argument |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `efe6f6a` | Inspect Gaussian damping and direct Schwartz inversion. | The pinned Mathlib supplies the inversion pair for Schwartz functions. | The unrestricted power score is unbounded at large positive log coordinates. | A smooth cutoff gives direct inversion. An unrestricted scalar supremum removes the cutoff. |
| 2026-12-21, `50eb0d3` | Prove the Fourier product formula, smoothness, cutoff removal, positive perturbation and exact recovery. | Lean compiler exit 0 in both modules after correcting explicit projections, norm domination and variable binding in Fubini. | Replay and review pending. | No explicit infinite series or sample integral in the defining formula. |
| 2026-12-21, `2389a25` | Derive one numerical algorithm from sampled frequencies. | Finite error budget and an explicit query count. | The dense tensor grid is exponential in dimension. | Other algorithms, including T2, can target the same optimized quantity. |

### T4-A and B. Exact expression

Let $p=M+2$ and $\mu$ dominate the individual $R_i$, for instance $\mu=M^{-1}\sum_iR_i$. Put $f_i=dR_i/d\mu$ with finite nonnegative real versions. The following parameters $d,r$ run independently over the reals. Write $\delta_d=(1+|d|)^{-1}$ and set

$$Z_d(x)=(\log(f_i(x)+\delta_d))_{i=1}^M,\qquad
\Phi_d(t)=\int_X\exp(2\pi\mathrm i\,t\cdot Z_d(x))\,d\mu(x).$$

Take the smooth cutoff $\chi_r$ from `Power.cutoff` equal to one on the ball of radius $1+|r|$ about zero, vanishing outside radius $2+|r|$, and taking values in $[0,1]$. Set

$$h_{w,r}(y)=\chi_r(y)\left(\sum_i(w_i\exp y_i)^p\right)^{1/p},\qquad
\widehat h_{w,r}(t)=\int_{\mathbb R^M}e^{-2\pi\mathrm i\,t\cdot y}h_{w,r}(y)\,dy.$$

All weights, including zeros, belong to the original simplex. The expression is

$$T=1-\inf_w\inf_{d\in\mathbb R}\sup_{r\in\mathbb R}
\operatorname{Re}\int_{\mathbb R^M}\Phi_d(t)^n\widehat h_{w,r}(t)\,dt.$$

This is a comparison with the benchmark using the same power score as T1 and T3. Its defining expression contains one function-valued law input, two ordinary $M$-dimensional integrations and $M+2$ real optimization variables subject to the $M$ nonnegativity inequalities and one equality for the weights. The two auxiliary integrations are over Euclidean variables with explicitly specified kernels. The exponent $n$ appears only in a single scalar power. $O(M)$ arithmetic and elementary-function terms suffice when reusing $\mu$ and the density vector. The analytic formula requires a continuum of frequencies. A requirement that only polynomially many **scalar** single-law integrals may be retained exactly is stronger and remains unresolved here.

For the proof, at least one weight is positive, making the expression inside the root strictly positive throughout Euclidean space. Thus the kernel is smooth and compactly supported, so both it and its transform are integrable. Fourier inversion applies at every point. For any measurable vector $Z$ and smooth compactly supported $h$, inserting the sum of $n$ independent copies in the inverse transform, then applying Fubini, gives

$$\mathbb E h(Z_1+\cdots+Z_n)=\int\widehat h(t)(\mathbb E e^{2\pi\mathrm i\,t\cdot Z})^n\,dt.$$

The complex phases have modulus one, so $\lvert\widehat h\rvert$ supplies the integrable majorant. The product expectation is used only to prove the equality. Taking $Z=Z_d$ in this argument, the vector of exponentials of the sum has entries $\prod_{j=1}^n(f_i(X_j)+\delta_d)$. The uncut weighted norm of this vector is integrable by the pointwise dimension bound and the integrability of each factor. The cutoff can only decrease the score, and it is eventually equal to one at each fixed vector as $r$ runs through increasing integers. Dominated convergence thus identifies the supremum over **real** $r$ with the uncut expectation. No radial monotonicity of the cutoff is needed.

The score after removing the cutoff increases coordinatewise with the density perturbation. The zero perturbation is a lower bound. Along $d\to+\infty$ it is attained in the limit by dominated convergence with the perturbation-one score as majorant. This proves the equality with the optimized integrated power norm, including when some density entries vanish. There is no need for continuity of the laws or for uniform boundedness of the chosen derivatives. The identity of integrals alone even holds for arbitrary $\mu$ with the frozen real version of the derivative, as distinct from the risk bounds which require domination.

For dominating $\mu$, the exact finite comparison is

$$T\in[0,1],\qquad
1-\sqrt S+\sqrt S E/4\le T\le E,\qquad 1-T\le2S,
\qquad 1-\sqrt{1-B}\le T\le1-(1-B)^2.$$

Here $B$ retains every choice of common mixture weights, orders and directions from the statement. See [T1-A](T1_construct_01.md#t1-a-comparison-with-the-full-optimization) for an additional, informal decomposition via arbitrary common auxiliary laws. The Lean proof compares directly through the risk and does not rely on that decomposition. The imported T3 declaration is used to reuse the finite comparison after proving equality to the same integrated score. No polynomial moments occur in the definition of `fourierConverse`.

### T4-C. Deterministic evaluation from finitely many frequency samples

The following optional evaluation uses the same one-observation transform and a positive trigonometric kernel. It avoids numerical integration of unbounded frequency tails of $\widehat h$. The proof uses the uncut expectation in T4-B. All numerical statements remain sketches.

Take $\mu$ to be the uniform average. Then $0\le f_i\le M$ almost everywhere. At absolute target $\tau=2^{-a}$, integer $a\ge2$, choose

$$d=64n/\tau,\quad \delta=\delta_d,\quad
H=n\left\lceil\log_2((M+1)/\delta)\right\rceil,\quad
\rho=\tau/(128H).$$

The change in the integrated score from the perturbation is at most $(1+\delta)^n-1\le2n\delta\le\tau/32$. Indeed the norm difference is bounded by the weighted sum of the nonnegative product increments, whose integrals all equal $(1+\delta)^n-1$. The expectation of the perturbed score is at most $(1+\delta)^n\le2$. The sum of the $n$ vectors $Z_d/H$ belongs to $[-1,1]^M$ almost surely. Denote this sum by $u$ in the argument only.

Use the torus of period four in each coordinate and the periodic piecewise linear map $\psi$ joining $(-2,0),(-1,-1),(1,1),(2,0)$ on one period. This is 1-Lipschitz for circular distance and equals the identity on $[-1,1]$. Define the node score

$$G_w(v)=\|(w_i e^{H\psi(v_i)})_i\|_p.$$

It lies in $[0,e^H]$, and $G_w(u)$ equals the perturbed score. Set

$$L=\left\lceil8\rho^{-2}\left(H+\left\lceil\log_2(4096M/(\tau\rho^2))\right\rceil\right)\right\rceil,\qquad N=2L+1,\qquad D=N^M.$$

Use nodes $v_\ell=4\ell/N$ for $\ell\in\{0,\ldots,N-1\}^M$, modulo four, and the normalized trigonometric polynomial

$$K_L(s)=\frac{4^L\cos^{2L}(\pi s/4)}{\binom{2L}L}
=\sum_{k=-L}^{L}c_k e^{2\pi\mathrm i k s/4},
\qquad c_k=\binom{2L}{L-k}/\binom{2L}L.$$

Since $c_0=1$ and $N>2L$, the discrete average of $K_L$ over any translate of the $N$ nodes is one by finite geometric sums. Thus $D^{-1}\prod_i K_L(u_i-v_{\ell,i})$ gives a probability vector over nodes at fixed $u$. Taking its expectation gives the computable probabilities

$$P_\ell=D^{-1}\operatorname{Re}
\sum_{k\in\{-L,\ldots,L\}^M}
\left(\prod_i c_{k_i}\right)e^{-2\pi\mathrm i k\cdot\ell/N}\Phi_d(k/(4H))^n.$$

The same $D$ oracle values serve all simplex candidates. They require one-observation integrals of bounded complex phases. The cost of preparing $\mu$, the densities and the requested integral enclosures is specific to the input representation and is separate from the arithmetic. Calls under each $R_i$ instead of the average cost up to $M$ times as many integrals.

For circular distance at most $\rho$ in every coordinate, the node score differs from $G_w(u)$ by at most $(e^{H\rho}-1)G_w(u)$. Its expected error on these nodes is at most $4H\rho=\tau/32$. For a single coordinate outside that interval, $K_L\le N e^{-L\rho^2/4}$. This uses the central binomial coefficient as the largest of $2L+1$ terms and $\cos t\le e^{-t^2/2}$ on $[-\pi/2,\pi/2]$, obtained by integrating $\tan t\ge t$ for $t\ge0$ and using symmetry. The bad nodes have total probability at most $MN e^{-L\rho^2/4}$. Their error is at most $e^H$ times that quantity, which is at most $\tau/128$ by $N e^{-L\rho^2/8}\le24\rho^{-2}$ and the choice of $L$. Consequently $\sum_\ell P_\ell G_w(v_\ell)$ approximates the perturbed expectation uniformly in $w$.

For arithmetic, choose a power of two $\eta$ with

$$\tau/(512D(n+1)2^{2H})<\eta\le\tau/(256D(n+1)2^{2H}).$$

Request dyadic approximations of the complex phases and oracle outputs within Euclidean distance $\eta$, then divide each approximation by $1+\eta$. Their moduli are at most one and their errors are at most $2\eta$. With the rational $c_k$ kept exact, each resulting $P_\ell$ has error at most $2(n+1)\eta$ by telescoping. The sum of absolute errors is at most $2D(n+1)\eta$, so the score error is at most $\tau/128$ and the approximate node weights have absolute sum at most two. Node scores evaluated to absolute $\tau/64$ add at most $\tau/32$. Sums and products of the rational approximants can be taken exactly. The grid phases use rational multiples of $2\pi$ reduced modulo a period. For example the alternating arctangent series at $1/5$ and $1/239$ in Machin's identity supply $\pi$ to $b$ bits in $O(b)$ terms. The identity follows by tangent addition with the angle in $(0,\pi/2)$. Taylor series at bounded arguments give the required complex exponentials. Real exponentials have arguments bounded by $H$, so the Taylor remainder is at most $e^H H^{m+1}/(m+1)!$ and $m=O(H+b+1)$ terms suffice by the factorial lower bound $(k/e)^k$. The norm can use the nonnegative truncated exponential approximants, exact integer powers and bisection on $[0,2^{2H}+1]$ for the root. Input exponentials to absolute $\tau/128$ suffice by the weighted norm triangle inequality. No real-operation oracle beyond the explicitly assumed single-law integrals is needed.

Use a weight grid of denominator $U=\lceil16M/\tau\rceil$ with at most $W=(U+1)^M$ candidates. Approximating any weight vector by one at $\ell_1$ distance at most $2M/U$ costs at most $\tau/8$ in the unperturbed objective, which is 1-Lipschitz. Taking the minimum preserves the uniform error budget. The displayed errors together with a final rounding error of $\tau/8$ give absolute error below $\tau$.

With $b=\lceil\log_2(1/\eta)\rceil+4$ input bits per component, binomial coefficients need $O(L)$ bits. Common denominators for the exact rational phase and oracle products after scaling have bit length polynomial in $n,M,L,b$ since there is one shared dyadic denominator, one rescaling denominator, and $\binom{2L}L$ is common to every Fourier coefficient. $O(\log D)$ additional bits suffice to sum $D$ magnitudes of at most one. The work outside the oracle is bounded by $(D^2+WD)\operatorname{poly}(n,M,L,b)$ bit operations. Storing the $D$ computed node weights and frequencies while streaming the simplex grid uses $D\operatorname{poly}(n,M,L,b)$ bits. This estimates a direct, dense implementation.

To preserve the tests, for an absolute approximation $t$ use $T^-=\max(0,t-\tau)$. As in T1-E, $\tau\le E/(16M)$ suffices by the finite slack and $S\ge1/M$. If $E>0$, the condition $\tau\le T^-/(16M)$ eventually certifies sufficient precision without $E$. A separate exact pairwise singularity test allows termination at $E=0$. With general enclosures and no such test a fixed absolute tolerance remains available. The cost of relative or certificate-level precision cannot be bounded here in terms of $n,M$ alone.

## Tightness and cost

| Test | Full mixture compared with $E$ | Proposed bound compared with the mixture and $E$ | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite sample accuracy | $1-\sqrt S\le B\le E$ by F1 | T4-B including slack and direct comparison with $B$ | Local compiler exit 0. See outcome for subsequent checks. |
| Error exponent | Both lower and upper limits match $E$ for exponential and linear growth. | Both limits match $B,E$ in both regimes including exact zero errors. | $E/2\le T\le E$ and T4-D |
| Success exponent | Exponential can lose a factor two as in T1-C. Linear both limits vanish. | Both limits equal the true ones for exponential and linear growth. | $S\le1-T\le 2S$ and T4-D |
| Both endpoint-rate sets | Same as $E$ on both paths, including boundaries. | Same as $E$ and $B$ on both paths, including boundaries. | Pointwise comparison, T4-D. The set classification is separate in E1 and L1. |

Let $C_0=2+nM/\tau$. Then $H=O(n\log C_0)$, $\log L=O(\log C_0)$ and $b=O((n+M)\log C_0)$. Substitutions below are upper bounds.

| Quantity | General $n,M$ | Exponential path | Linear path |
| --- | --- | --- | --- |
| Formula and observation integrals | $O(M)$ terms, one parameterized integral over $X$, two auxiliary $M$-dimensional integrals, continuum of frequencies | $O(e^{n\gamma})$ terms, same continuum | $O_\gamma(n)$ terms, same continuum |
| Parameters, constraints and optimization dimensions | $M$ weights, two scalar optimizations, $M+1$ constraints | $O(e^{n\gamma})$ | $O_\gamma(n)$ |
| Dense work, queries and memory at $\tau$ | $\exp(O(M\log C_0))$ outside individual-law costs | $\exp(O_\gamma(e^{n\gamma}(n+\log(1/\tau))))$ | $\exp(O_\gamma(n\log(n/\tau)))$ |
| Input bits | $O((n+M)\log C_0)$ | $O_\gamma(e^{n\gamma}(n+\log(1/\tau)))$ | $O_\gamma(n\log(n/\tau))$ |

## Impossibility and recovery

The exact transform avoids the infinite monomial expansion from T3. Its dependence on a continuum of joint Fourier moments is explicit. This construction does not show that a finite list of scalar moments suffices, nor does its dense quadrature rule establish a universal lower bound. The [T2 algorithm](T2_coord_01.md) addresses randomized evaluation under a different access model.

## Independent audit

Pending. The author checked the [Schwartz inversion theorem](https://www2.math.upenn.edu/~gressman/analysis/14-inversion.html) and the pinned Mathlib proof in `Mathlib/Analysis/Fourier/Inversion.lean`, including `Real.tendsto_integral_gaussian_smul'` and `Continuous.fourierInv_fourier_eq`. The actual Lean dependency is the Schwartz transform pair in `Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean`. Fourier inversion is established literature. The direct frequency-grid cost requires separate review. No empirical numerical results are asserted.

## Formal verification

Source revision `2389a25a4b1438af31e0d74eea8c7a3ef8e821493ab4422e92a057be7246cbfa`. Exact theorem types are in the linked modules.

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| T4-A | [Fourier product expectation](../../Statement/PowerFourier.lean) | `2389a25`, `Statement.PowerFourier`, `MinimaxTesting.Power.fourierValue_eq` | Below | Compiler exit 0 | Pending |
| T4-B | [Compact score and removal](../../Statement/PowerFourier.lean) | Same module, `MinimaxTesting.Power.score_smooth`, `scoreKernel_eq`, `sup_cutoff` | Below | Compiler exit 0 | Pending |
| T4-B | [Exact arbitrary-law comparison](../../Statement/PowerFourierTransform.lean) | `2389a25`, `Statement.PowerFourierTransform`, `MinimaxTesting.Experiment.fourierScore_sup`, `fourierScore_eq`, `fourierConverse_eq`, `fourierConverse_bounds` | Below | Compiler exit 0 | Pending |
| T4-C | Cost and numerical accuracy have no formal declarations. | Pending | Pending | Pending | Pending |
| T4-D | Transfer to sequences follows by equality to the integrated score. | See coordinator's [exponent module](../../Statement/Exponents.lean). | Pending | Pending | Pending |

The local compiler commands below produced no output and exited with status 0 after corrections. Lean version 4.37.0-rc1 on aarch64-unknown-linux-gnu, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. The two cache preparation calls completed with status 0, decompressing already cached files.

```sh
source .lake/env.sh
export LEAN_NUM_THREADS=1
flock .lake/lean.lock lake exe cache get Mathlib.Analysis.Fourier.Inversion
flock .lake/lean.lock lake exe cache get Mathlib.Analysis.Distribution.SchwartzSpace.Fourier Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
export LEAN_PATH=$(cat .lake/leanpath)
flock .lake/lean.lock lean Statement/PowerFourier.lean -o .lake/build/lib/lean/Statement/PowerFourier.olean
flock .lake/lean.lock lean Statement/PowerFourierTransform.lean -o .lake/build/lib/lean/Statement/PowerFourierTransform.olean
```

The main independent verification command follows. Repeat for the other separately cited declarations with their own module and declaration names. The author has not performed the independent axiom check or kernel replay.

```sh
bash scripts/verify.sh theorem Statement.PowerFourierTransform MinimaxTesting.Experiment.fourierConverse_bounds
```

## Outcome

The [joint synthesis replay](../logs/synthesis-01d1a31.log) at `01d1a31` passed the permitted axiom audit (propext, Classical.choice, Quot.sound) and both kernels, exit 0. Lean4Lean checked 53,521 declarations. The only unrelated files at launch were an audit note and a separate untracked precision experiment. The cited modules were committed and unchanged. The numerical algorithms are outside this target. [A4](A4_fourier_01.md) reviewed the identity and separate cost estimates. Replicate using `bash scripts/verify.sh theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis`. The [joint target](../../Statement/Synthesis.lean) verifies the elementary cutoff identity, its use in the transformed converse and the finite and limiting comparisons. Computational counts and T4-C remain sketches. The dependency tables above preserve the initial checks.
