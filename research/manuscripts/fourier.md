# A single-observation criterion for minimax identification at arbitrary growth rates

## Abstract

A transform of the joint vector of likelihoods from **one observation** gives a lower bound on the worst-case probability of incorrect identification. Its error is within a factor $1-1/(M+2)$ of the optimal error from below. Its complementary success probability is between the true optimum and twice that value. They preserve both lower and upper exponents. Under exponential or linear growth at any fixed positive rate they preserve every limiting error and the two sets of rates giving reliable discrimination and near-certain error. We give explicit finite sample tests, including tests for permanent guarantees when the experiments change across rows. The displayed formula integrates over all frequencies. We make no claim of polynomial numerical evaluation.

## The experiment and the transform

Let $n\ge1$, $M\ge2$. Under label i the observations are independent with law $R_i$ on an arbitrary measurable space. A single measurable randomized rule outputs exactly one label. Write $r=e_n^\star$ for the infimum of its maximum error and $S=1-r$. Write B for the [full optimized mixture converse](../../Statement.lean#L85-L118). The auxiliary product-law mixture is common to all labels, with every probability vector allowed. The Rényi order and direction can be optimized for each label, including infinite divergences. We use the [verified mixture theorem](mixture.md) in this full form.

Choose any dominating probability $\mu$ on the observation space. Such a measure exists. Let $f_i$ be the nonnegative real version of $dR_i/d\mu$, changing infinite values to zero on a null set. Put $p=M+2$, $a=1-1/p$. For a real parameter d set

$$Z_d(x)=\left(\log\left(f_i(x)+(1+|d|)^{-1}\right)\right)_{i=1}^M,
\qquad \Phi_d(t)=\int e^{2\pi\mathrm i\,t\cdot Z_d(x)}\,d\mu(x).$$

For $b(s)=e^{-1/s}$ when $s>0$ and $b(s)=0$ otherwise, put $\chi(s)=b(s)/(b(s)+b(1-s))$. For $w$ in the closed probability simplex and $u\in\mathbb R$, define

$$h_{w,u}(y)=\chi\left(u-\sum_i y_i^2\right)
\left(\sum_i(w_i e^{y_i})^p\right)^{1/p},
\qquad
\widehat h_{w,u}(t)=\int_{\mathbb R^M}e^{-2\pi\mathrm i\,t\cdot y}h_{w,u}(y)\,dy.$$

The criterion uses the real number

$$T=1-\inf_{w}\inf_{d\in\mathbb R}\sup_{u\in\mathbb R}
\operatorname{Re}\int_{\mathbb R^M}\Phi_d(t)^n\widehat h_{w,u}(t)\,dt.$$

The law input is the parameterized integral $\Phi_d(t)$. All M likelihoods refer to the same observation. The two other integrations are Euclidean, each of dimension M. There are M weight coordinates with M sign constraints and one normalization, and two additional scalar parameters. For a fixed experiment the sample size enters the displayed transform only through the nth power. The family of experiments may itself depend on n. Counting the displayed integrals as formulas does not bound how many scalar queries to $\Phi$ are needed for numerical evaluation.

## Theorem 1. Finite comparisons

For every dominating probability, T belongs to $[0,1]$. It satisfies

$$a r\le T\le r,\qquad 1-\sqrt S+\sqrt S\,r/4\le T,\qquad
S\le1-T\le\min\{S^a,M^{1/p}S\}\le2S.$$

In direct comparison with the full mixture,

$$1-\sqrt{1-B}\le T\le 1-(1-B)^2,\qquad 1-\sqrt S\le B\le r.$$

This is a comparison of two optimized bounds. We do not replace any of the optimizations inside B by a fixed order or a restricted class of weights. The [equal-table theorem](mixture-gap.md) shows why a method that retained only B would lose information about the success exponent.

### Proof

For a smooth compactly supported h, Fourier inversion and independence give

$$\int_{\mathbb R^M}\widehat h(t)\Phi_d(t)^n\,dt
=\mathbb E_{\mu^{\otimes n}}h\left(\sum_{j=1}^n Z_d(X_j)\right).$$

The integrable modulus $|\widehat h(t)|$ bounds the modulus of the integrand before averaging. This justifies Fubini. The cutoff in $h_{w,u}$ is smooth and compactly supported. At least one weight is positive, so the expression inside the root is strictly positive at every finite vector. The identity therefore applies even at the boundary of the simplex.

As u increases through integers the cutoff is eventually one at each fixed vector. It is always between zero and one. The norm without the cutoff is integrable by the sum bound for nonnegative coordinates and independence. Thus dominated convergence gives the supremum over real u. The resulting expression is increasing in the positive perturbation of the densities. The unperturbed value is a lower bound. Taking d to positive infinity attains this lower bound in the limit, by domination by the integrable expression with perturbation one. Consequently

$$1-T=\inf_w\int\left\|\left(w_i\prod_{j=1}^n f_i(x_j)\right)_{i=1}^M\right\|_p\,d\mu^{\otimes n}(x).$$

The product-space integral is used here to prove the comparison. The defining transform above evaluates only single-observation law integrals.

For a nonnegative vector z, its p-norm is between its maximum and $M^{1/p}$ times the maximum, and is at most $\|z\|_\infty^a\|z\|_1^{1/p}$. The sum of the coordinates in the last display integrates to one. Hölder's inequality therefore bounds the norm integral by the ath power of the integral of the maximum. By the dual part of the verified mixture theorem the minimum of the latter integral over w is S and is attained. Apply the upper inequalities at that minimizing weight and the lower one at every weight. This proves the success inequalities since $M\le2^{M+2}$.

The tangent bound $S^a\le1-ar$ gives the relative error comparison. As $a\ge3/4$, $S^a\le\sqrt S\,S^{1/4}\le\sqrt S(1-r/4)$. This gives the remaining margin. Finally $B\le r$ yields the displayed lower comparison with B, and $1-B\le\sqrt S$ gives the upper comparison.

## Theorem 2. Growth rates, including boundaries

Fix the whole array of experiments indexed by admissible $(n,M)$ before varying $\gamma>0$. It may have unrelated rows. For either $m(n)=\lceil e^{n\gamma}\rceil$ or $m(n)=\lceil n\gamma\rceil$, use $r_n,B_n,T_n$ at $(n,m(n))$. Disregard the finite inadmissible prefix. For any $x\in\mathbb R$,

$$r_n\to x\quad\Longleftrightarrow\quad T_n\to x.$$

For $x=0,1$ the same equivalence holds with $B_n$ in place of $T_n$. Hence in each regime the reliable rates are precisely the positive γ where the displayed single-observation transform tends to zero. The strong-converse rates are precisely those where it tends to one. Membership at an endpoint uses this same test. When the first set is an initial interval or the second is a final interval, their respective transition values are the supremum and infimum in the positive-rate domain with its extended endpoints. An empty or full set has no interior transition.

For a probability sequence v, set $D_n(v)=-n^{-1}\log v_n$, taking $+\infty$ at zero. The lower limits of $D_n(r),D_n(B),D_n(T)$ agree and their upper limits agree. Both limits in this sense also agree for $D_n(1-r)$ and $D_n(1-T)$.

### Proof

Since $m(n)\to\infty$ in both regimes, the relative error estimate forces $r_n-T_n\to0$. This also covers intermediate limits and nonconvergence. The square-root comparison transfers the two endpoint tests for B. For errors, the same comparison gives $r_n/2\le B_n,T_n\le r_n$. For success use the factor two in Theorem 1. Each pair has identical zero locations, and the scaled logarithms at all other positions differ by at most $\log(2)/n$. Taking extended lower and upper limits proves the assertions.

## Theorem 3. Simultaneous irregular behaviour

Select any countably infinite list of distinct pairs (growth law, positive rate). Write $m_i(n)$ for the corresponding label count. For arbitrary prescribed $u_{i,n}\in[0,1]$ there is **one** array of experiments on the natural numbers such that for each i, eventually in n,

$$r_{n,m_i(n)}=u_{i,n}(1-1/m_i(n)).$$

In particular, the two rate sets need not be intervals. Prescribe the same endpoint at two rates and the opposite endpoint at a rate strictly between them, extending the list by other distinct rates. The same prescription permits intermediate limits and oscillations. The onset need not be uniform in i.

### Proof

Two distinct paths eventually differ at every cell of their respective rows. Within a growth law the unrounded gap diverges. Across laws the exponential eventually dominates the linear path. At each cell use the target of the first listed path meeting it, with zero if none meets it. For each i only finitely many earlier paths can interfere, and eventually none does. The [joint realization theorem](moments.md) realizes the resulting table times $1-1/M$. The factor tends to one on every listed path.

## Theorem 4. Finite sample tests

For any admissible $(n,M)$ and $0\le\varepsilon\le1$ the following implications hold, with $a=1-1/(M+2)$.

| Target | Sufficient | Necessary |
| --- | --- | --- |
| $r\le\varepsilon$ | $T\le a\varepsilon$ | $T\le\varepsilon$ |
| $r\ge1-\varepsilon$ | $T\ge1-\varepsilon$ | $T\ge\max\{a(1-\varepsilon),1-2\varepsilon\}$ |

The threshold separations are $\varepsilon/(M+2)$ and $\min\{(1-\varepsilon)/(M+2),\varepsilon\}$ respectively. These are score gaps. No bound on the distance between qualifying sample indices is asserted.

### Proof

Apply Theorem 1 directly, using the success comparison for the second necessary condition. For fixed M or either choice $M=m(n)$ in Theorem 2, take the sets of valid indices satisfying the sufficient, target and necessary columns, respectively. The first is contained in the second and the second in the third. These inclusions survive replacing each set by the valid starting indices for which every subsequent valid index belongs to that set. Thus the first qualifying index is the minimum of the actual set when nonempty. A permanent guarantee uses the minimum of the corresponding tail set when nonempty. An empty necessary set precludes success for that target. An empty sufficient set alone does not settle the target.

## Theorem 5. Certified numerical enclosures

Given $|z-T|\le\delta$, put $y=\max(0,z-\delta)$. If $8M\delta\le y$, then

$$1-\sqrt S\le y\le r,\qquad S\le1-y\le3S.$$

Along any sequence satisfying this rule eventually, y preserves both lower and upper exponents and both endpoint tests. This statement assumes the enclosure. At zero risk a positive radius cannot pass the stopping test.

### Proof

The lower endpoint has $0\le y\le T$ and $T-y\le2\delta\le r/(4M)$. Blind guessing gives $1/M\le S\le\sqrt S$. The margin in Theorem 1 absorbs this loss, and $1-y\le2S+r/(4M)\le3S$. The same logarithmic comparison now uses a factor of three for success.

## Formal record

All references use source revision `01d1a31`, with prefix `MinimaxTesting`. See the [joint declaration](../../Statement/Synthesis.lean#L17) and [replay log](../logs/synthesis-01d1a31.log). No empirical measurement enters these theorems.

| Result | Lean declarations and definitions |
| --- | --- |
| Theorem 1, transform | [Power.fourierValue_eq](../../Statement/PowerFourier.lean#L28), [Power.explicitCutoff_formula](../../Statement/PowerExplicit.lean#L27), [Experiment.explicitFourierConverse_power](../../Statement/PowerExplicit.lean#L133) |
| Theorem 1, comparison | [Experiment.powerConverse_bounds](../../Statement/PowerFinite.lean#L65), [Experiment.powerConverse_finite](../../Statement/PowerFinite.lean#L88), [Power.dimension_factor](../../Statement/PowerScalar.lean#L77), [Power.success_margin](../../Statement/PowerScalar.lean#L88), [FourierTests.cell_tests](../../Statement/FourierTests.lean#L54), [mixtureProof](../../Statement/Formal.lean) |
| Theorem 2 | [FourierTests.all_limits](../../Statement/FourierTests.lean#L82), [FourierTests.fourier_tests](../../Statement/FourierTests.lean#L138), [Transfer.decay and Transfer.matching](../../Statement/Exponents.lean#L17) |
| Theorem 3 | [Realization.prescribe](../../Statement/RatePaths.lean#L70) |
| Theorem 4 | [FourierTests.sampleTests and FourierTests.sample_sets](../../Statement/FourierTests.lean#L122) |
| Theorem 5 | [FourierTests.enclosure_stop, FourierTests.margin and FourierTests.precision_limits](../../Statement/ScorePrecision.lean) |
