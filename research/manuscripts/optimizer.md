# Pairwise overlap and finite optimization of a minimax testing bound

## Abstract

The sum of pairwise likelihood overlaps gives a common scale for approximating a lower bound on minimax error. Dividing the power norm deficit by the corresponding pointwise sum yields a score in $[0,1]$ for every weight vector. We estimate its optimized value under any supplied finite distribution. For $0<\eta\le1$, fix approximate gains in $[0,M/\eta]$ within $\eta$ of the exact gains in each coordinate for every weight vector and draw. Then multiplicative updates using one fresh draw per step give errors between $-6\eta$ and $2\eta$ except with probability at most $2/(N\eta^2)$ after a specified horizon $N$. We also bound the effect of rounding individual densities before taking products. Applying the finite optimization guarantee to an experiment requires control of the proposal mass and its approximation to the target score.

## Theorem 1. An overlap scale for the power deficit

Fix $n\ge1$ and $M\ge2$. Under label $i$ the data have law $R_i^{\otimes n}$ for arbitrary probability measures on a common measurable space. A single measurable randomized rule selects one label. Write $r=e_n^\star$ for the infimum over such rules of the largest error probability over labels. Put $S=1-r$. The [mixture converse](../../Statement.lean#L85-L118) $B$ uses one common mixture of the product laws, the full closed weight simplex and separate choices of Rényi order and direction for each label.

Set $p=M+2$. For $w$ in the closed probability simplex $\Delta_M$ and $z\in[0,\infty)^M$, let $wz$ denote componentwise multiplication and put

$$
H(z)=\sum_{i<j}\min(z_i,z_j),\qquad
G_w(z)=w\cdot z-\|wz\|_p,\qquad
h_w(z)=\frac{G_w(z)}{H(z)}.
$$

We set $h_w(z)=0$ at $H(z)=0$. Then $0\le h_w(z)\le1$ and $H(z)h_w(z)=G_w(z)$ everywhere.

For any reference probability $\mu$ take the real Radon–Nikodym derivatives $f_i$ of the absolutely continuous parts of $R_i$ relative to $\mu$, setting infinite values to zero on a null set. Under $\nu=\mu^{\otimes n}$ write $x_i=\prod_{k=1}^n f_i(X_k)$ and $\mathbb E=\mathbb E_\nu$. Then

$$
A=\sum_{i<j}\mathbb E\min(x_i,x_j)=\mathbb E H(x).
$$

**Assume now that $\mu$ dominates all $R_i$.** For every $w$,

$$
r\le A\le M(M-1)r,\qquad
T_w=1-\mathbb E\|wx\|_p=\mathbb E[H(x)h_w(x)].
$$

Thus when $A>0$, $T_w/A$ is the mean of a bounded score under density $H(x)/A$ relative to $\nu$. Write $T=\sup_w T_w$, the [Fourier bound](fourier.md) in its integrated power norm representation. Suppose real numbers $s,\widehat A,\epsilon$ satisfy

$$
0\le\epsilon,\qquad 20M^3\epsilon\le1,\qquad
A/2\le\widehat A\le2A,\qquad |s-T|\le\epsilon A.
$$

Then $y=\max\{0,s-2\epsilon\widehat A\}$ satisfies

$$
0\le T-y\le\frac r{4M},\qquad
1-\sqrt S\le y\le r,\qquad S\le1-y\le3S.
$$

Here $T$ witnesses the formal predicate `Approved` for $(n,M,r,B,y)$. That predicate asks for some experiment and dominating law with these $n,M,r,B$ and a Fourier score in $[y,y+r/(4M)]$. The proof uses the given experiment. If $A=0$ then $r=T=0$, and the hypotheses force $s=\widehat A=y=0$. A probability law with density $H/A$ requires positive mass.

### Proof

The norm is at most the sum of the nonnegative coordinates. Choose $i$ maximizing the **unweighted** $z_i$. Keeping $w_i z_i$ in the lower bound on the norm leaves

$$
0\le G_w(z)\le\sum_{j\ne i}w_j z_j
\le\sum_{j\ne i}\min(z_i,z_j)\le H(z).
$$

This proves both pointwise statements, including the zero case. The products are integrable by independence, so linearity gives the mass identity. Domination gives $\mathbb E x_i=1$, whence the expression for $T_w$.

A measurable rule choosing the first largest $x_j$ has error under $i$ at most $\sum_{j\ne i}\mathbb E\min(x_i,x_j)\le A$. Conversely every rule with selection probabilities $K_i$ satisfies

$$
\min(x_i,x_j)\le x_i(1-K_i)+x_j K_i\qquad(i\ne j).
$$

Integrating bounds each overlap by twice the largest error of the rule. Take the infimum and sum over unordered pairs.

The [finite Fourier comparisons](../../Statement/PowerFourierTransform.lean#L176-L192) give $1-\sqrt S+\sqrt S\,r/4\le T\le r$ and $1-T\le2S$. The subtraction in $y$ covers the error in $s$, and clipping at zero preserves $y\le T$. Hence

$$
T-y\le\epsilon A+2\epsilon\widehat A\le5\epsilon A
\le5\epsilon M^2r\le r/(4M).
$$

Uniform guessing gives $1/M\le S\le\sqrt S$. The margin $\sqrt S\,r/4$ covers the loss, and $1-y\le 2S+r/(4M)\le3S$.

## Theorem 2. Finite optimization with approximate mean gains

For the optimization results allow $M\ge1$. The pointwise bounds of Theorem 1 also hold at $M=1$, when $H=G_w=h_w=0$. Take any finite collection $z_1,\ldots,z_D\in[0,\infty)^M$ with $D\ge1$ and any $\pi\in\Delta_D$. Entries and masses may vanish. Define

$$
F(w)=\sum_j\pi_j h_w(z_j),\qquad P=\sup_{w\in\Delta_M}F(w),\qquad
u_i(w)=(1-\eta)w_i+\eta/M,\quad 0<\eta\le1.
$$

For a single vector $z$, set $a=u(w)z$ and define

$$
d_i(a)=(a_i/\|a\|_p)^{p-1},\qquad
q_i=\frac{z_i(1-d_i(a))}{H(z)},\qquad
g_i(w,z)=(1-\eta)q_i+\frac{\eta}{M}\sum_k q_k .
$$

Use $d(0)=0$ and $q=0$ when $H(z)=0$. The mean gain $\bar g(w)=\sum_j\pi_j g(w,z_j)$ has entries in $[0,M/\eta]$. For every $v,w\in\Delta_M$,

$$
w\cdot\bar g(w)=F(u(w)),\qquad
v\cdot\bar g(w)\ge F(u(v)),\qquad
F(w)\le F(u(w))+\eta,\qquad F(w)\le1 .
$$

Fix a map $b\colon\Delta_M\to[0,M/\eta]^M$ with $\|b(w)-\bar g(w)\|_\infty\le\eta$ for every $w$. Use

$$
\alpha=\eta^2/M,\qquad N\in\mathbb N,\quad N\ge1,\quad
\log M\le N\alpha\eta .
$$

Start at $w_{0i}=1/M$. For $0\le t<N$ use $b_t=b(w_t)$ and compute

$$
D_t=w_t\cdot b_t,\qquad
w_{t+1,i}=\frac{w_{ti}(1+\alpha b_{ti})}{1+\alpha D_t},\qquad
\widehat P=\frac1N\sum_{t<N}D_t .
$$

Then $P-4\eta\le\widehat P\le P+\eta$. The estimate uses dot products taken before each update. The theorem gives no accuracy guarantee for the last iterate.

### Proof

The vector $d(a)$ has entries in $[0,1]$, conjugate norm at most one and $a\cdot d(a)=\|a\|_p$. Indeed for $a\ne0$, $\sum_i d_i(a)^{p/(p-1)}=\sum_i(a_i/\|a\|_p)^p=1$, and the zero case is immediate. On functions constant on disjoint unit intervals, dividing the duality map in [Muga and van der Zee, (2.4), p. 13](https://arxiv.org/pdf/1511.04400#page=13) by $\|a\|_p$ gives $d(a)$ for $a\ne0$. Hölder's inequality gives

$$
q_i\ge0,\qquad u(w)\cdot q=h_{u(w)}(z),\qquad v\cdot q\ge h_v(z).
$$

For $H(z)=0$ both scores vanish. Since $u_i(w)\ge\eta/M$ and $u(w)\cdot q\le1$, each $q_i\le M/\eta$. The same cap holds for $g_i$. Now $v\cdot g(w,z)=u(v)\cdot q$, and

$$
h_{u(w)}(z)\ge(1-\eta)w\cdot q\ge(1-\eta)h_w(z)\ge h_w(z)-\eta .
$$

Averaging proves the asserted support and smoothing inequalities.

For either choice of gains in Theorems 2 and 3 the weights stay positive. Fix $v\in\Delta_M$ and set $V_t=\alpha^{-1}\sum_i v_i\log w_{ti}$. Applying $(1-\eta)x\le\log(1+x)\le x$ for $0\le x\le\eta$ to the update gives

$$
D_t\ge (1-\eta)v\cdot b_t+V_t-V_{t+1},\qquad
V_0=-\log M/\alpha,\qquad V_N\le0.
$$

The cap ensures $\alpha b_{ti}\le\eta$. This is the Prod regret argument of [Cesa-Bianchi, Mansour and Stoltz, §3, Lemma 2 and (6)–(7)](https://arxiv.org/pdf/math/0602629#page=8), with their step equal to $\alpha$ and the quadratic correction bounded by $\eta$ times the payoff.

The approximation changes any simplex dot product by at most $\eta$. Thus $D_t\le F(u(w_t))+\eta\le P+\eta$ and $v\cdot b_t\ge F(v)-2\eta$. As $F(v)\le1$, $(1-\eta)v\cdot b_t\ge F(v)-3\eta$. Summing costs at most another $\eta$ per step from $\log M/(\alpha N)$. Take the supremum over $v$.

## Theorem 3. One fresh draw per update

Keep the data, $\eta,\alpha,N$, initialization and update of Theorem 2. Now fix a map $b(w,j)$ with values in $[0,M/\eta]^M$ satisfying

$$
\|b(w,j)-g(w,z_j)\|_\infty\le\eta
\qquad\text{for every } w\in\Delta_M,\quad 1\le j\le D.
$$

At each step draw $J_t$ with law $\pi$ independently of the past and use $b_t=b(w_t,J_t)$. Then

$$
\Pr\{\widehat P<P-6\eta\ \text{or}\ \widehat P>P+2\eta\}
\le\frac{2}{N\eta^2}.
$$

The formal probability averages over $\pi$ at each step, starting at the uniform weight and total zero. Its terminal value is the indicator that the total lies outside $[N(P-6\eta),N(P+2\eta)]$. This allows equality at either endpoint. The bound concerns the supplied finite law and can exceed one for short runs.

### Proof

Before sampling, fix one $v$ with $F(v)>P-\eta$. As in Theorem 2, now for each individual draw,

$$
h_v(z_{J_t})-3\eta+V_t-V_{t+1}\le D_t
\le h_{u(w_t)}(z_{J_t})+\eta .
$$

Center the lower score at $F(v)$ and the upper score at $F(u(w_t))$. Write $L_N,U_N$ for the respective sums of centered scores. Summing the inequalities and using the horizon condition gives

$$
N(P-5\eta)+L_N\le N\widehat P\le N(P+\eta)+U_N .
$$

Each increment has conditional mean zero and absolute value at most one because $w_t$ is fixed given the past. Expanding the square shows that the conditional expectation of each squared partial sum increases by at most one. In particular $\mathbb E_{\pi^{\otimes N}}(L_N^2+U_N^2)\le2N$. A violation forces $L_N<-N\eta$ or $U_N>N\eta$. Markov's inequality proves the bound. The conditional centering also appears in [Cesa-Bianchi, Conconi and Gentile, §2, Lemma 1](https://papers.nips.cc/paper_files/paper/2001/file/01931a6925d3de09e5f87419d9d55055-Paper.pdf#page=3). The present proof uses only second moments.

## Theorem 4. Rounding densities before multiplication

Fix $\beta\in[0,1]$ and an integer $d\ge0$. For real $t,s$ let $Q_t(s)$ return the first member of $t,t\beta,\ldots,t\beta^d$ at most $s$, or zero if none qualifies. Thus the only possible values are zero and $t\beta^k$ for $0\le k\le d$, with $\beta^0=1$ even at $\beta=0$. Levels may coincide.

Return to Theorem 1 with $\mu=M^{-1}\sum_i R_i$. Use the same grid for all labels. Put

$$
\tilde x_i=\prod_{k=1}^n Q_M(f_i(X_k)),\qquad
Y=\mathbb E H(\tilde x),\qquad Z_w=\mathbb E G_w(\tilde x),\qquad
\delta=M^n\beta^d .
$$

For every $w\in\Delta_M$,

$$
Y\le A,\qquad \beta^n A\le Y+M^2\delta,\qquad
Z_w\le T_w,\qquad \beta^n T_w\le Z_w+\delta .
$$

The rounded coordinates can have means below one. This is why $Z_w$ integrates the entire deficit. For integers $J\ge1$ the choice $\beta=J/(J+1)$ belongs to $[0,1]$ and satisfies, for all integers $n,b\ge0$,

$$
\beta^n\ge1-n/J,\qquad \beta^{Jb}\le2^{-b}.
$$

### Proof

For the mean law $\sum_i f_i=M$ almost everywhere. The cap $0\le f_i(X_k)\le M$ holds simultaneously for all $i,k$ almost surely under $\nu$. For $0\le s\le M$, the measurable threshold rule has $0\le Q_M(s)\le s$ and either $Q_M(s)\ge\beta s$ or $s\le M\beta^d$. Multiplying the relative bounds, or bounding one small factor by $M\beta^d$ and every other factor by $M$, gives

$$
0\le\tilde x_i\le x_i,\qquad \beta^n x_i\le\tilde x_i+\delta .
$$

For nonnegative vectors $x,y$ with $cx_i\le y_i+\delta$ and $c,\delta\ge0$, take $a=wy$ in the norm support from Theorem 2. Then

$$
cG_w(x)\le\sum_i c w_i x_i(1-d_i(a))
\le G_w(y)+\delta .
$$

Each minimum in $cH(x)$ is bounded by its counterpart in $H(y)$ plus $\delta$, giving $cH(x)\le H(y)+M^2\delta$. Apply these comparisons to the product bounds in both directions, using $c=1$ and zero additive error for $\tilde x\le x$. All integrands are integrable by domination by finite sums of the original densities. Integration proves the claims. Bernoulli's inequality applied to $\beta\ge1-1/J$ and to $(1+1/J)^J\ge2$ proves the two bounds on powers.

For a related use of geometric intervals, [Bhattacharyya et al., §5, Definition 7 and Algorithm 1, pp. 5–6](https://arxiv.org/pdf/2502.10527#page=5) use conditional means within bins of a likelihood ratio in a binary product comparison. Here the grid rounds each density downward relative to the common mean law.

## Scope of the estimates

The product integrals above serve the comparison proof. Theorems 2 and 3 take a finite objective as input. To use $s=\widehat A\widehat P$ in Theorem 1 one must account for both terms in

$$
s-T=\widehat A(\widehat P-P)+(\widehat A P-T).
$$

The optimization bounds control the first term given the mass. The second term requires a link from the supplied finite law to the experiment. Theorem 4 controls rounding for each weight. Sampling from the required law is a separate problem. The probability bound alone cannot certify a particular run. The results here leave the costs of preparing the law, computing gains to the required precision and generating fresh draws open.

## Formal record

All four results are parts of [MinimaxTesting.streaming](../../Statement/Streaming.lean#L15-L79) in module `Statement.Streaming` at `e6d5475`. The [replay](../logs/streaming-e6d5475.log) covers that conjunction and its dependencies. The score tolerance conjunct exports the existential condition $\mathrm{Approved}$ and the resulting accuracy and success bounds. The estimate $0\le T-y\le r/(4M)$ for this experiment is checked inside the [proof of Experiment.proposal_approved](../../Statement/ProposalPrecision.lean#L22-L40), where $T$ is the chosen witness. Names below have prefix `MinimaxTesting`.

| Result and conjunct | Proof declarations |
| --- | --- |
| Theorem 1, [normalization and mass](../../Statement/Streaming.lean#L16-L29) | [Power.normalize, Experiment.proposal_mass and Experiment.proposal_score](../../Statement/OverlapProposal.lean#L57-L117), [Experiment.totalOverlap_bounds](../../Statement/Certificate.lean#L38-L69) |
| Theorem 1, [score tolerance](../../Statement/Streaming.lean#L30-L35) | [Experiment.fourierConverse_eq and Experiment.fourierConverse_bounds](../../Statement/PowerFourierTransform.lean#L176-L192), [Realization.ceiling](../../Statement/Realization.lean#L18), [Experiment.proposal_approved and Experiment.proposal](../../Statement/ProposalPrecision.lean#L17-L67), [FourierTests.Cell](../../Statement/FourierTests.lean#L39-L42), [FourierTests.Approved and FourierTests.margin](../../Statement/ScorePrecision.lean#L12-L28), [Transfer.Accurate](../../Statement/Transfer.lean#L12-L13) |
| Theorem 2, [support](../../Statement/Streaming.lean#L36-L43) | [Power.normal_bounds and Power.gain_support](../../Statement/PowerSupport.lean#L15-L85), [MW.mix_support](../../Statement/NormalizedOptimization.lean#L32-L76), [MW.direction_props](../../Statement/FiniteOptimizer.lean#L29-L54) |
| Theorem 2, [optimization](../../Statement/Streaming.lean#L44-L53) | [MW.step and MW.regret](../../Statement/Multiplicative.lean#L17-L111), [MW.estimate_bound](../../Statement/Optimization.lean#L19), [MW.optimize](../../Statement/FiniteOptimizer.lean#L69-L114) |
| Theorem 3, [probability](../../Statement/Streaming.lean#L54-L64) | [MW.online_step and MW.shift_square](../../Statement/OnlineStep.lean#L24-L75), [MW.failure and MW.tail](../../Statement/OnlineTail.lean#L10-L65), [MW.online](../../Statement/OnlineOptimizer.lean#L10-L66) |
| Theorem 4, [grid and powers](../../Statement/Streaming.lean#L65-L68) | [Power.grid_budget](../../Statement/GridBudget.lean#L9-L38), [Power.grid and Power.grid_finite](../../Statement/DensityGrid.lean#L9-L32) |
| Theorem 4, [integrals](../../Statement/Streaming.lean#L69-L78) | [Experiment.meanLaw_spec](../../Statement/CertificateMean.lean#L70-L76), [Power.grid_products](../../Statement/DensityGrid.lean#L53-L81), [Power.deficit_comparison and Power.pair_comparison](../../Statement/DensityBounds.lean#L10-L57), [Experiment.rounded_integrals](../../Statement/DensityIntegral.lean#L51-L110) |
