# Finite random tapes and simultaneous bounds for minimax error

## Abstract

We realize the random draws of a minimax error estimator as functions of finite tapes of fair bits. Capping rejection at each draw bounds the number of fair bits, but the probability of completing a run depends on its history. We count the mass of completed, accurate reports under the original uniform tape law. Fix one experiment and its required one-observation inputs at each sample size $n$ and label count $M$. For integer $L\ge1$ allocate $K=2Ln(n+1)M(M+1)$. The probability of an abort or an inaccurate report is at most $2/K$ at that cell. The reported bounds hold simultaneously at all cells with probability at least $1-1/(2L)$. Almost surely the asymptotic comparisons hold for both growth laws and every positive real rate at once. For each cell we assume either that all pairwise overlaps vanish or that a positive overlap scale and fixed cumulative probabilities of the specified accuracy are supplied. The tree construction is existential. The costs of obtaining the one-observation inputs and of constructing and evaluating the tree remain open here.

## 1. The experiment and the report

An admissible cell is an integer pair $n\ge1,M\ge2$. Fix an arbitrary measurable space and probability laws $R_1,\ldots,R_M$ on it. Under label $i$ the $n$ observations have law $R_i^{\otimes n}$. The unknown label is deterministic. The [minimax error](../../Statement.lean#L28-L75) is

$$
r=e_n^\star=\inf_{\kappa}\max_i \sum_{j\ne i}\int\kappa_j\,dR_i^{\otimes n},
$$

where one measurable rule $\kappa$ takes values in the probability simplex at every sample. Write $B_{\rm mix}$ for the [full optimized mixture converse](../../Statement.lean#L87-L118). It uses one common mixture of the product laws, all simplex weights including zeros, and separate optimization over Rényi orders above one and both directions for each label. For positive candidate errors, infinite forward and reverse divergences give contributions $0$ and $-\infty$, respectively. Explicitly, let $P_i=R_i^{\otimes n}$ and $Q_w=\sum_iw_iP_i$. The bound is the infimum of $a\in(0,1]$ satisfying

$$
\sup_{w\in\Delta_M}\sum_i\sup_{\lambda>1}\max\left\{
(1-a)^{\lambda/(\lambda-1)}e^{-D_\lambda(P_i\Vert Q_w)},
\ 1-a^{(\lambda-1)/\lambda}
e^{(\lambda-1)D_\lambda(Q_w\Vert P_i)/\lambda}\right\}\le1,
$$

where $D_\lambda(P\Vert Q)=(\lambda-1)^{-1}\log\int(dP/dQ)^\lambda\,dQ$ when $P\ll Q$, and is infinite otherwise. The random bits in this paper estimate a scalar bound. They play no role in the definition of $\kappa$.

We call a score $y$ **approved** at $(n,M,r,B_{\rm mix})$ if there exists a [Fourier score](fourier.md) $t$ at that cell with those risk and mixture values such that

$$
0\le t-y\le \frac{r}{4M}.
$$

More precisely, the witness consists of an experiment with those two scalar values and a dominating probability $\nu$ for its one-observation laws $S_i$. With $p=M+2$, the score equals

$$
t=1-\inf_{w\in\Delta_M}
 \int\left\|\left(w_i\prod_{j=1}^n \frac{dS_i}{d\nu}(x_j)\right)_{i=1}^M\right\|_p
 \,d\nu^{\otimes n}(x).
$$

This identity describes the score of the witness. The estimator never queries this integral. Approval is existential and gives no identification of the witness with the supplied experiment. We derive its consequences for the supplied risk and full mixture in §6.

### Inputs and parameters

Set $\mu=M^{-1}\sum_i R_i$, $f_i=dR_i/d\mu$ and

$$
o_{ij}=\int\min(f_i,f_j)\,d\mu .
$$

We distinguish two inputs. A **silent** cell has $o_{ij}=0$ for every $i\ne j$. It uses a deterministic zero report. A **positive** cell comes with distinct $i,j$ and an integer $b\ge0$ satisfying $o_{ij}\ge2^{-b}$. It also needs the fixed prefix replies below. These hypotheses include the choice of branch. We give no procedure for deciding exact vanishing from approximate replies.

For a positive cell let $K$ be a positive integer. For positive integers $q$ put $\ell(q)=1+\lfloor\log_2 q\rfloor$. The parameters are

$$
\begin{aligned}
Q&=440M^3, & \eta&=1/Q, & J&=nQ, & \beta&=J/(J+1),\\
u&=\ell(Q)+(n+2)\ell(M)+bn, & d&=Ju, & C&=(d+2)^M,\\
s&=\ell(6n)+M\ell(d+2)+u, & \delta&=2^{-s}, & D&=2^s+2C,\\
E_0&=(J+1)^{nd}, & W&=D^n E_0, & N&=M^2Q^3+2KQ^2,\\
H&=N(2n+2), & R&=\ell(KH).
\end{aligned}
$$

Here $N$ counts optimizer stages, $H$ bounds categorical draws and $R$ caps the trials per draw. The bound on bits per trial is

$$
B=1+n\big(s+2+M\ell(d+2)\big)+nd\,\ell(J+1)+(n+2)\ell(M).
$$

For one observation, encode each density by digit $k+1$ for the first threshold $M\beta^k\le f_i$ encountered in order $k=0,\ldots,d$. Use digit zero if none is reached. Decode $k+1$ to $M\beta^k$ and zero to zero. For every ordered pair $\lambda$, fix a bijection between slots $0,\ldots,C-1$ and full $M$-digit vectors. The order may depend on $\lambda$. Write $F_{\lambda,j}$ for the $\mu$-probability that the encoded slot is strictly below $j$. This input concerns all coordinates of **one** observation.

For every pair, including diagonal pairs, the replies $a_j$ in its order satisfy $a_0=0$, $a_C=1$ and $|a_j-F_{\lambda,j}|\le\delta$ for $0\le j\le C$. Off the diagonal require $a_j=A_j/2^s$ for integers $0\le A_j\le2^s$. Fix the orders and reply functions before drawing any bits. The replies need not be monotone. No requirement is placed on replies beyond $C$.

## 2. Integer rows for the proposal

For a pair $\lambda=(i,j)$ and a word $\xi$ of $n$ slots in that order, let $z_\lambda(\xi)$ be the coordinatewise product of the decoded vectors. Write $v_\lambda$ for the corrected slot law defined below. The [ideal proposal](sampling.md) draws the full vector with unnormalized weight

$$
\frac12\min\big(z_\lambda(\xi)_i,z_\lambda(\xi)_j\big)
\prod_{t=1}^n v_\lambda(\xi_t)
\qquad (i\ne j).
$$

Diagonal pairs have zero weight. Let $A'$ be the total mass over pairs and words. It is positive for the positive input of §1. The two orientations of a pair can have different corrected laws.

**Theorem 1 (integer representation).** In each off-diagonal order, suppress the pair subscript and put

$$
P_j=A_j+2j,\qquad v(l)=\frac{c_l}{D},\qquad c_l=P_{l+1}-P_l .
$$

The counts $c_l$ are nonnegative integers summing to $D$. A retained slot has nonzero digits in both selected coordinates. Group it by the corresponding exponent pair $k\in\{0,\ldots,d\}^2$ and let $g_k$ be the sum of its group's counts. Define integer tables on exponent sums by

$$
U_0(z)=\mathbf1_{\{z=(0,0)\}},\qquad
U_{m+1}(z)=\sum_k g_k U_m(z-k).
$$

A negative coordinate or a coordinate exceeding $md$ gives $U_m=0$. On $\{0,\ldots,nd\}^2$ set $h(z)=\max(z_1,z_2)$ and define

$$
V_\lambda(z)=U_n(z)M^n J^{h(z)}(J+1)^{nd-h(z)},\qquad
T_\lambda=\sum_z V_\lambda(z).
$$

The four rows below realize the ideal proposal by normalizing their integer counts at positive totals. The scale multiplies the unnormalized real row. In particular $\sum_{i\ne j}T_{(i,j)}=2WA'$.

| Draw | Integer count | Scale | Upper bound on row total |
| --- | --- | --- | --- |
| Ordered pair $\lambda$ | $T_\lambda$ for distinct labels, zero on the diagonal | $2W$ | $2WM^{n+2}$ |
| Endpoint $z$ given $\lambda$ | $V_\lambda(z)$ | $W$ | $WM^n$ |
| Increment $k$ at $z$ with $m+1$ letters remaining | $g_k U_m(z-k)$ | $D^{m+1}$ | $D^{m+1}$ |
| Slot $l$ in the selected group | $c_l$ inside, zero elsewhere | $D$ | $D$ |

All these row totals are at most $2^B$. For every pair and word, including those outside the proposal's support, every decoded product coordinate times $E_0$ is a natural number at most $E_0M^n$.

**Proof.** Dyadic replies can be supplied directly. For an interior raw answer $x$ of absolute error at most $2^{-(s+1)}$, take

$$
A_j=\left\lfloor 2^s\min(1,\max(0,x))+\tfrac12\right\rfloor .
$$

Clipping cannot increase the distance to the true probability, and rounding adds at most half a tick. Truncating exact probabilities also suffices. Set the endpoints exactly in either case. The consecutive numerator difference is at least $2^s(F_{\lambda,l+1}-F_{\lambda,l})$ since the two errors together cost at most two ticks. The endpoints are $0,D$. Thus $P_j/D$ is exactly the corrected cumulative law $(a_j+2j\delta)/(1+2C\delta)$ of the ideal sampler. The common denominator after correction is $D$, with no power-of-two requirement.

If a group occupies an interval $[l,r)$, its full row has integer prefix $P_{\min(r,\max(l,j))}-P_l$ at $j$. Reindexing just those slots gives prefix $P_{l+j}-P_l$ for $0\le j\le r-l$. Both totals equal $P_r-P_l$, including empty intervals. Orders with these intervals exist for each distinct pair. The general count identities allow any order.

The entry $U_m(z)/D^m$ is the mass of words of length $m$ that survive all discards and have exponent sum $z$. The recursion follows by separating the first slot. The sum of these masses is at most one. The smaller decoded product at a retained endpoint is $M^n\beta^{h(z)}$. Clearing its denominator gives the stated endpoint row. The factor $1/2$ for an orientation accounts for the pair scale $2W$.

A pair selected with positive probability has a positive endpoint total. An endpoint selected with positive probability has $U_n(z)>0$. At each backward step an increment selected with positive probability gives both $g_k>0$ and $U_m(z-k)>0$. Choose a slot in that group, prepend it to a word drawn from the predecessor, and continue until the empty word. The factors $g_k$ and the successive table entries cancel in the normalized probabilities. This recovers the product of corrected slot probabilities tilted by the pair minimum. Zero-total rows are never needed along a positive branch.

Finally, $D\le2^{s+2+M\ell(d+2)}$ and $q\le2^{\ell(q)}$ bound the displayed totals by $2^B$. A decoded coordinate vanishes if any of its digits is zero. Otherwise, with exponent sum $j\le nd$, its numerator over $E_0$ is $M^nJ^j(J+1)^{nd-j}$. This proves the coordinate claim.

## 3. The estimator and the cost of rejection

Start with $w_i=1/M$ and accumulator $x=0$. At each of $N$ stages draw one proposal vector $z$. For clarity, the update from the [sampling theorem](sampling.md) is given here in full. Set

$$
\begin{aligned}
p&=M+2,\qquad \alpha=\eta^2/M,\qquad
v_i=\big((1-\eta)w_i+\eta/M\big)z_i,\\
m(z)&=\tfrac12\sum_i\sum_{j\ne i}\min(z_i,z_j),\qquad
g_i=\frac{z_i}{m(z)}\left(1-(v_i/\|v\|_p)^{p-1}\right).
\end{aligned}
$$

Use zero for division by zero. Let $a_i$ be the largest $k/Q\le g_i$ with $k\in\{0,\ldots,MQ^2\}$. Form

$$
G_i=(1-\eta)a_i+\frac{\eta}{M}\sum_j a_j,\qquad
c=\sum_i w_iG_i,\qquad
(x,w_i)\longmapsto\left(x+c,\frac{w_i(1+\alpha G_i)}{1+\alpha c}\right).
$$

The cost $c$ uses the old weights. After the last stage return the score

$$
y(x)=\max\{0,A'(x/N)-44\eta A'\}.
$$

Let $\mathrm{ok}(x)$ mean that $y(x)$ is approved, $1-\sqrt{1-r}\le y(x)\le r$ with $r\in[0,1]$, and $1-y(x)\le3(1-r)$. This is a mathematical test on the final accumulator. An observer of the report need not know whether it passes.

We use the verified ideal result from [Theorem 1 of the sampling paper](sampling.md). For the inputs in §1, $A'>0$ and $N>0$. With a fresh ideal draw at every stage, the probability of failing $\mathrm{ok}$ is at most $1/K$. In particular this result already accounts for the geometric grid, the fixed cumulative replies and the rounded gains.

### One row

Take a row with nonnegative integer counts $w'_i$, positive total $T$ and cumulative sums $p_j=\sum_{i<j} w'_i$ in any enumeration starting at zero. Set $a=\lceil\log_2 T\rceil$ and $U=2^a$. Then $a\le B$ for the rows of Theorem 1, and $T\le U<2T$. Each trial uses $a$ fair bits to draw a uniform integer in $[0,U)$. Use the first integer $t<T$ and return the index with $p_i\le t<p_{i+1}$. This strict upper inequality skips all zero counts. A binary search on a row of length $q$ uses at most $\lceil\log_2 q\rceil$ interior prefix probes, with the total supplied separately.

After $R$ unsuccessful trials the draw returns a failure flag $\bot$. For comparison, [Saad, Freer, Rinard and Mansinghka, Algorithm 3](https://arxiv.org/pdf/2003.03830#page=5) give the dyadic rejection and cumulative search with unrestricted retries.

**Theorem 2 (retained mass).** For a row as above, the unconditional probability of returning $i$ is

$$
q_i=\rho_R(T)\frac{w'_i}{T},\qquad
\rho_R(T)=1-\left(\frac{U-T}{U}\right)^R\in[1-2^{-R},1].
$$

Use these weights in every sum over the four kinds of choice, with no normalization after rejection. Denote the resulting terminal functional by $F$. In detail, assign value $f(x)$ at a completed run, and at each node sum each child's value times $q_i$. For an event $D_*$ on the final accumulator let $I(D_*)$ be its ideal probability. With any integer trial cap $R\ge0$,

$$
(1-2^{-R})^H I(D_*)\le F(\mathbf1_{D_*})\le I(D_*).
$$

For the cap $R=\ell(KH)$ this gives

$$
1-F(\mathbf1_{\rm ok})\le \frac1K+\frac H{2^R}\le\frac2K .
$$

**Proof.** Of the $U^R$ row tapes, $(U-T)^R$ fail. Counting by the position of the first accepted integer shows that each integer below $T$ has the same number of preimages. Exactly $w'_i$ integers select $i$. The interval for $\rho_R$ follows from $U<2T$. This count also covers a row with $T=1$ and zero bits per trial, and a cap of zero at which a draw always fails.

Only positive totals occur on selected branches. In the formal recursion $\rho_R(0)$ is set to one on unused rows. The retention bounds propagate through a sum with nonnegative weights. At each draw the lower bound gains a factor $1-2^{-R}$ and the upper bound remains the ideal value. One vector uses two initial draws and two per backward step. Induction through the $N$ updates therefore gives the factor with exponent $H=N(2n+2)$. The ideal probabilities of a test and its complement sum to one. Apply this to $\mathrm{ok}$ and use $(1-2^{-R})^H\ge1-H2^{-R}$ and $KH\le2^{\ell(KH)}$. This argument counts every abort at the node where it occurs. Conditioning the entire run on survival would divide by a global factor even though the individual factors depend on the path.

## 4. A finite law including aborts

For the concrete cell law, fix an integer $L\ge1$ and use

$$
K=K(L,n,M)=2Ln(n+1)M(M+1).
$$

Theorem 2 bounds the missing good mass for any positive integer $K$. The following realization of the report uses the particular budget above.

**Theorem 3 (finite tape law).** For each positive cell with the specified data there is one adaptive tree of depth at most $H$ that, at the specified cap $R$, returns an optional accumulator $X_*$ on the uniform space

$$
\Omega_{H,B,R}=\{0,1\}^{\{1,\ldots,H\}\times\{1,\ldots,R\}\times\{1,\ldots,B\}},
\qquad |\Omega_{H,B,R}|=2^{HBR}.
$$

The `Tree.run` counter charges at most $HBR$ bits in tested trials on **every** tape. For every real test $h$ on $\{\bot\}\sqcup\mathbb R$,

$$
\mathbb E h(X_*)=h(\bot)+F\big(x\mapsto h(x)-h(\bot)\big).
$$

In particular, abort probability is $1-F(1)$. The full bad event is

$$
D_{\rm bad}=\{X_*=\bot\}\ \cup\
  \{X_*\in\mathbb R,\ \neg\mathrm{ok}(X_*)\},
\qquad
\mathbb P(D_{\rm bad})=1-F(\mathbf1_{\rm ok})\le2/K .
$$

The factor $2/K$ includes both sources of failure. The numerical report is $y(X_*)$ on completion and zero on abort. A completed zero and a flagged abort remain distinct when defining $D_{\rm bad}$. Outside this set the report is approved for the supplied $r,B_{\rm mix}$. For a silent cell, $r=0$ and a singleton law with report zero and empty bad set satisfies the same validity requirement.

**Proof.** First, $F$ is a finite sum of point evaluations with nonnegative weights. This property holds for a deterministic leaf and is preserved by multiplying outer and inner weights when composing finite sums. Using the all-true event in Theorem 2 gives $F(1)\le1$. One obtains a probability law by adjoining mass $1-F(1)$ at $\bot$. It agrees with $F$ on tests extended by zero at $\bot$. Subtracting the constant $h(\bot)$ yields the displayed expectation identity, which allows repeated output values.

To obtain the uniform tape law, assign one block of $R$ trials of $B$ bits to each depth. A node fixes the row, its cumulative sums and its width $a\le B$ from the preceding successful indices, before reading its block. Take the first $a$ bits of each trial. Splitting each trial into a prefix and unused suffix leaves the prefix tape uniform. Exhausting a row's trials without acceptance halts the run. A successful index selects a child, which uses only the remaining blocks. Every tested trial, including a rejected trial, contributes $a$ bits to the count. The unused trials, padding and unused blocks after an early leaf contribute zero.

For a test extended by zero on failure, split the uniform sum over tapes into nested averages over the first block and the remaining blocks. The inner average gives the selected child's mean on success and zero on failure. In a general row with $a\le B$, let $\sigma_i$ be the fraction of the $2^{aR}$ trial tapes that select $i$, including all failures in the denominator. These are the `Random.subLaw` weights. The recursion `Tree.capped` uses the leaf test at a leaf and the sum of child means weighted by $\sigma_i$ at each node. The outer average has exactly these weights, so induction gives this recursion for every real test. Its definition also covers $2^a<T$, where one cannot in general replace $\sigma_i$ by the expression for $q_i$ in Theorem 2. For indicators of events on the optional output, the probability is exactly the number of satisfying tapes divided by $2^{HBR}$. When the node widths satisfy $T\le2^a\le2T$, the capped mean of a test valued in $[0,1]$ and extended by zero on failure is at most its ideal mean and loses at most $H2^{-R}$. The exact expectation identity itself requires no such comparison hypothesis.

For the estimator tree enumerate each finite row, take its integer cumulative sums and attach continuations to positive-weight branches. Here every node uses $a=\lceil\log_2 T\rceil$, so `Cap.tape_row` identifies $\sigma_i$ with $q_i$ from Theorem 2. Zero-weight branches can be filled by dummy leaves, since no tape selects them. Positivity in Theorem 1 supplies the next required row. Induct first over the remaining letters, then add the endpoint and ordered pair, then repeat over the remaining optimizer stages using the updated weights and accumulator. The resulting tree realizes $F$ simultaneously for every test. Applying the identity to the indicator of $D_{\rm bad}$ proves the probability assertion. For the silent branch the [zero-overlap result](certificates.md) gives zero risk and [the ideal zero report is approved](../../Statement/SamplingScale.lean#L35). There is no sampling in that branch.

## 5. One probability space for all cells

Fix an array of experiments, one per admissible $(n,M)$. The spaces, laws, overlap inputs, orders and replies may vary from cell to cell. Keep all of these fixed when comparing paths. There is one report per cell, shared by all rates that visit it.

**Theorem 4 (coupling and simultaneous confidence).** Suppose each pair of nonnegative integers $(n,M)$ has a finite probability vector $\pi_{nM}$ on a set of indices, with arbitrary singleton laws allowed at inadmissible pairs. There are measurable index maps $g_{nM}$ of a single uniform variable on $[0,1)$ such that every subset $D$ of the index set has probability

$$
\mathbb P\{g_{nM}\in D\}=\sum_{i\in D}\pi_{nM}(i).
$$

These maps can be chosen from the sizes and weights alone. For each fixed choice of integer $L\ge1$, risk and mixture arrays, bad subsets and numerical reports, suppose that every admissible cell satisfies both conditions below.

* Its bad subset has weight at most $2/K(L,n,M)$.
* Each index outside that subset has an approved score for the cell's risk and mixture.

The resulting reports are measurable in each cell. There is a measurable event $G$ of probability at least $1-1/(2L)$ avoiding all bad subsets simultaneously. Moreover, almost surely there exists a row cutoff beyond which every $M\ge2$ avoids its bad subset. The event and cutoff can depend on the specified data.

The probability bounds also hold on any supplied common probability space with the same marginal failure bounds. More generally, if the bad sets $D_{nM}$ on this space have outer probabilities at most $2/K(L,n,M)$ at admissible cells, then for integers $d_0\ge1,e_0\ge2$,

$$
\mathbb P^*\left(\bigcup_{n\ge d_0,\ M\ge e_0}D_{nM}\right)
\le \frac1{L d_0 e_0}.
$$

**Proof.** For each finite probability vector, successively assign half-open subintervals of $[0,1)$ whose lengths are its weights. Zero weights receive empty intervals. Extend the map outside $[0,1)$ arbitrarily by a constant. Under Lebesgue measure restricted to $[0,1)$, each subset of indices has precisely the sum of its weights. Composing with a finite output table gives a measurable report. This is the finite case of uniform randomization. See [Vákár and Ong, §10, Lemmas 5 and 6](https://arxiv.org/pdf/1810.01837v2#page=29) for a kernel formulation and the addition of a failure outcome.

For the general bound, countable subadditivity and telescoping give

$$
\mathbb P^*\left(\bigcup_{n\ge d_0,\ M\ge e_0}D_{nM}\right)
\le\frac1L
 \sum_{n\ge d_0}\frac1{n(n+1)}
 \sum_{M\ge e_0}\frac1{M(M+1)}
=\frac1{L d_0 e_0}.
$$

At $(d_0,e_0)=(1,2)$ take the complement of a measurable hull of the union. With $e_0=2$, the set admitting no row cutoff lies in every tail union and hence has outer probability zero. This reasoning needs no independence between cells. For a related use of a summable budget and restriction to a tail see [Howard, Ramdas, McAuliffe and Sekhon, Appendix A.1, equation (46)](https://arxiv.org/pdf/1810.08240#page=26).

**Application to the tapes.** At a positive cell use the uniform vector on the $2^{HBR}$ tapes from Theorem 3, indexed by any finite enumeration, and its bad set and numerical output table. At a silent cell use the singleton. Both laws satisfy the two validity premises, so the coupling theorem applies. The formal result exports the cell laws and the implication for supplied arrays as separate conjuncts. Uniformity within each tape is preserved. The common real variable is a way to place the marginals on a probability space, with no claim of generating the whole infinite array from a finite tape.

## 6. Consequences for the four tests

**Theorem 5 (finite bounds, sample sets and limits).** On $G$, write $y$ for the score in any admissible cell. Put $S=1-r$ and $c_M=1-1/(M+2)-1/(4M)$. Then

$$
\begin{aligned}
1-\sqrt S&\le B_{\rm mix}\le r,\qquad
1-\sqrt S\le y\le r,\\
1-\sqrt{1-B_{\rm mix}}&\le y\le 1-(1-B_{\rm mix})^2,\\
c_M r&\le y,\qquad S\le 1-y\le \tfrac94 S.
\end{aligned}
$$

The first comparison for $B_{\rm mix}$ is deterministic. We obtain the comparisons involving $y$ from approval. In particular, observing a completed run alone gives no certificate of accuracy.

For any path $M=m(n)$ use only $n\ge1$ with $m(n)\ge2$. On the same event, for every $0<\varepsilon<1$, the following are inclusions of sets of such $n$.

$$
\begin{aligned}
\{y\le c_M\varepsilon\}
 &\subseteq\{r\le\varepsilon\}
 \subseteq\{y\le\varepsilon\},\\
\{y\ge1-\varepsilon\}
 &\subseteq\{r\ge1-\varepsilon\}
 \subseteq\{y\ge\max(c_M(1-\varepsilon),1-9\varepsilon/4)\}.
\end{aligned}
$$

The left tests are sufficient and the right tests are necessary. Their score thresholds differ by $(1-c_M)\varepsilon$ and $\min((1-c_M)(1-\varepsilon),5\varepsilon/4)$, respectively. For either $v=B_{\rm mix}$ or $v=y$, the square-root comparison also gives the sufficient reliability test $v\le1-\sqrt{1-\varepsilon}$ and necessary high-error test $v\ge1-\sqrt{\varepsilon}$.

The two displayed chains still hold after replacing each set by its valid indices from which **all** later valid indices belong to the set. Thus the first qualifying size and the first size with a permanent guarantee are separate questions. An empty necessary set precludes the target. The inclusions alone need not decide membership between thresholds, and impose no monotonicity.

Now consider

$$
m_{\exp}(n,\gamma)=\lceil\exp(n\gamma)\rceil,\qquad
m_{\rm lin}(n,\gamma)=\lceil n\gamma\rceil,\qquad \gamma>0 .
$$

On $G$, and also almost surely, the following assertions hold simultaneously for both paths and all positive rates. For a sequence $v_n$ in the unit interval on the relevant tail, write $\mathcal E(v)$ for the pair of lower and upper limits of $-n^{-1}\log v_n$, with $-\log0=+\infty$. Restrict the arrays to the indicated path.

$$
\begin{aligned}
\mathcal E(y)&=\mathcal E(r)=\mathcal E(B_{\rm mix}),\\
\mathcal E(1-y)&=\mathcal E(1-r),\\
r_n\to a&\ \Longleftrightarrow\ y_n\to a
\qquad(a\in\mathbb R),\\
r_n\to a&\ \Longleftrightarrow\ B_{{\rm mix},n}\to a
\qquad(a=0,1).
\end{aligned}
$$

Thus, separately for each growth law, the sets of rates for reliable discrimination and for error tending to one agree for all three quantities, including boundary membership. The report also preserves intermediate limits and failure of convergence. These statements require no interval hypothesis about either rate set.

**Proof.** For an approval witness $t$, the [Fourier comparisons](fourier.md) give

$$
1-\sqrt S+\frac{r\sqrt S}{4}\le t\le r,\qquad
\left(1-\frac1{M+2}\right)r\le t,\qquad 1-t\le2S.
$$

Uniform guessing gives $1/M\le S$. Consequently $t-y\le r/(4M)$ fits inside the extra square-root margin and is at most $S/4$. This gives the finite comparisons with risk. Monotonicity of $1-\sqrt{1-r}$ and the [mixture bounds](mixture.md) give the direct comparisons with $B_{\rm mix}$. Rearranging the bounds with $c_M>0$ gives the sample tests. Taking all later valid indices preserves inclusion.

For the limits we only need eventual approval. Theorem 4 supplies a single cutoff in $n$ uniform over $M\ge2$. Each path eventually has at least two labels, and both label counts tend to infinity at each fixed $\gamma>0$. The almost sure quantifier therefore precedes both path and rate choices. There is no union of exceptional events over real rates.

Each error bound lies between $r/2$ and $r$, so zeros agree exactly. On positive terms the normalized logarithms differ from the risk exponent at that size by at most $\log(2)/n$. The success comparison gives the analogous vanishing difference using the factor $9/4$. Finally $0\le r-y\le1-c_M\to0$, and the mixture sandwich gives the two endpoint equivalences.

**Comparison with the scalar mixture.** The separate [mixture gap theorem](mixture-gap.md) exhibits an array with success exponent $\gamma$ for $1-r$ and $\gamma/2$ for $1-B_{\rm mix}$ on every exponential path. On a linear path, the floor $1/M$ forces both success exponents to vanish, as it does for $1-y$ under eventual approval. The estimator uses information about the joint one-observation density vector beyond the scalar mixture value.

## 7. What the budget measures

Use $m=m_{\exp}(n,\gamma)$ or $m=m_{\rm lin}(n,\gamma)$ in this table, restricting to valid cells. Write $b_m$ for the supplied scale exponent at $(n,m)$. Subscripts $m$ on $d,s,B$ mean the exact formulas of §1 at $M=m,b=b_m$. Each line applies to a positive cell.

| Quantity | Substitution on either path |
| --- | --- |
| Confidence parameter | $K_m=2Ln(n+1)m(m+1)$ |
| Grid and prefix precision | $Q_m=440m^3,\quad d_m=nQ_m(\ell(Q_m)+(n+2)\ell(m)+nb_m),\quad \delta_m=2^{-s_m}$ |
| Slots per order | $(d_m+2)^m$ |
| Increment bins and full table positions per pair | $(d_m+1)^2$ and $(n+1)(nd_m+1)^2$ |
| Optimizer stages on $m$ weights | $N_m=m^2 Q_m^3+2K_m Q_m^2$ |
| Depth and trial cap | $H_m=(2n+2)N_m,\quad R_m=\ell(K_m H_m)$ |
| Upper bound on charged fair bits and number of possible tapes | $H_m B_m R_m$ and $2^{H_m B_m R_m}$ |

The first term of the stage count is $440^3\lceil\exp(n\gamma)\rceil^{11}$ on the exponential path and $440^3\lceil n\gamma\rceil^{11}$ on the linear path. The precision and bit budgets retain the cell's scale input. There is no bound here on the cost of certifying that input or supplying the prefix integrals. The tree proof uses an arbitrary finite enumeration and cumulative sums. Neither its construction cost nor the arithmetic work and memory for evaluating an entire trajectory follow from the fair-bit count.

## Formal record

Unless explicitly marked otherwise, the source for every row below is revision `46391183f3f36a29d6eaf2aac7d5a4d5a622d1634e93b7ec46aabc2cf3bf55a0`. Names have prefix `MinimaxTesting`. The [joint theorem MinimaxTesting.computation](../../Statement/Computation.lean#L87-L98) and its [base types](../../Statement/ComputationBase.lean) are the scope of the [kernel replay](../logs/computation-4639118.log). The links include component proofs and definitions used by that theorem.

| Result | Lean source |
| --- | --- |
| §1, experiment and approval | [Experiment.minimaxRisk and mixtureConverse](../../Statement.lean#L74-L118), [FourierTests.Cell](../../Statement/FourierTests.lean#L39), [FourierTests.Approved](../../Statement/ScorePrecision.lean#L12), [Experiment.fourierConverse_eq](../../Statement/PowerFourierTransform.lean#L176), [Experiment.powerConverse](../../Statement/PowerFinite.lean#L28) |
| §§1 and 7, parameters and inputs | [Experiment.meanLaw](../../Statement/CertificateMean.lean#L16), [Experiment.letterOverlap](../../Statement/CertificateOverlap.lean#L38), [Prefix.digit and Code](../../Statement/PushforwardGrid.lean#L27), [Prefix.encode and cdf_bins](../../Statement/Pushforward.lean#L61), [Prefix.close](../../Statement/PrefixLaw.lean#L29), [Counts.denom and Dyadic](../../Statement/Counts.lean#L61), [Counts.terminalDenom](../../Statement/CountsTerminal.lean#L13), [Prefix.width, levelBits and answerBits](../../Statement/SamplingBits.lean#L11), [Prefix.steps](../../Statement/SamplingScale.lean#L42), [Prefix.granularity, depth, base and tolerance](../../Statement/SamplingBudget.lean#L13), [Convolution.sizes](../../Statement/Convolution.lean#L23) |
| Theorem 1, correction and intervals | [Counts.rounding](../../Statement/CountsRounding.lean#L84-L91), [Counts.guarantees](../../Statement/CountsResult.lean#L13-L67), [Counts.numerator_prefix, interval and shorten](../../Statement/CountsPrefix.lean#L34), [Convolution.exists_ordered](../../Statement/ConvolutionPair.lean#L94) |
| Theorem 1, rows and width | [Counts.IntegerRow, Rows and rows](../../Statement/CountsRows.lean#L15), [Counts.table_scaled and sum_table_le_one](../../Statement/CountsTable.lean#L33), [Counts.power_eq, terminal_scaled and total_le](../../Statement/CountsTerminal.lean#L24), [Counts.mass_scaled and mass_le](../../Statement/CountsPool.lean#L33), [Counts.bitBound and bits](../../Statement/CountsBits.lean#L10), [Cap.word_data](../../Statement/CapData.lean#L18) |
| Theorem 1, ideal sampling | [SamplingClaims](../../Statement/ComputationBase.lean#L17-L116), [Convolution.transition_law and within_law](../../Statement/Convolution.lean#L107), [Convolution.backward_mass](../../Statement/ConvolutionBackward.lean#L91), [Convolution.choose_law and sample_eq](../../Statement/ConvolutionTilt.lean#L83), [Convolution.pooled_mass and pooled_law](../../Statement/ConvolutionProposal.lean#L56) |
| §3, optimizer and ideal guarantee | [ArithmeticClaims](../../Statement/ComputationBase.lean#L118-L140), [Power.gain](../../Statement/PowerSupport.lean#L60), [MW.smooth and pull](../../Statement/NormalizedOptimization.lean#L10), [MW.tick and roundGain](../../Statement/GainRound.lean#L16), [MW.step](../../Statement/Multiplicative.lean#L17), [Prefix.good](../../Statement/SamplingRisk.lean#L13), [Prefix.budget](../../Statement/SamplingBudget.lean#L41), [Cap.corrected](../../Statement/OutputCell.lean#L14) |
| Theorem 2, one row | [Random.guarantees](../../Statement/RandomResult.lean#L10-L57), [Random.lookup_spec](../../Statement/RandomLookup.lean#L88), [Random.draw_sum and draw_partition](../../Statement/RandomBlocks.lean#L79), [Random.sample_spec, hits_none and hits_some](../../Statement/RandomSampler.lean#L27), [Cap.keep_mem and kept_weight](../../Statement/Retention.lean#L23), [Cap.tape_row](../../Statement/CapRows.lean#L11) |
| Theorem 2, composition | [Cap.back_bound](../../Statement/CapSteps.lean#L48), [Cap.draw_bound](../../Statement/CapProposal.lean#L32), [Cap.run_bound, complement, loss and failure](../../Statement/CapRun.lean#L18), [Cap.attempts, attempts_bound and capped](../../Statement/CapBudget.lean#L12), [Cap.finite_bits](../../Statement/FiniteBits.lean#L17) |
| Theorem 3, finite law and silent cell | [Cap.LawClaims](../../Statement/Computation.lean#L19-L47), [Cap.terminal_discrete, terminal_event and terminal_bound](../../Statement/OutputRun.lean#L16), [Cap.Reports, report, report_bad and report_valid](../../Statement/OutputReport.lean#L16), [Cap.silent and cell](../../Statement/OutputCell.lean#L16), [Prefix.no_pair](../../Statement/SamplingScale.lean#L35) |
| Theorem 3, general tapes | [Tapes.size, cut_mean, call_spec and row_mean](../../Statement/TapesRow.lean#L14), [Random.subLaw](../../Statement/RandomTree.lean#L25), [Tapes.Tree.run and Tree.capped](../../Statement/Tapes.lean#L18-L48), [Tapes.run_bits, run_mean, run_bound, terminal_mean, terminal_count and guarantees](../../Statement/Tapes.lean#L29) |
| Theorem 3, estimator tree | [Cap.ExecutionClaims](../../Statement/Computation.lean#L49-L83), [Cap.realize_row](../../Statement/BitRealization.lean#L16), [Cap.realize_back and realize_word](../../Statement/BitBack.lean#L18), [Cap.realize_draw and realize_run](../../Statement/BitRun.lean#L13), [Cap.tape_reports and bit_cell](../../Statement/BitCell.lean#L23) |
| Theorem 4 and §7 | [AllCells.ValidLaw, uniform and realize](../../Statement/AllCellsCoupling.lean#L17), [AllCells.budget, tail, simultaneous, eventually_all and confidence](../../Statement/AllCells.lean#L48), [AllCells.coupling](../../Statement/AllCellsCouplingTests.lean#L20-L40) |
| Theorem 5, finite results | [mixtureProof](../../Statement/Formal.lean#L13), [Realization.ceiling](../../Statement/Realization.lean#L18), [Experiment.fourierConverse_bounds](../../Statement/PowerFourierTransform.lean#L182), [FourierTests.cell_tests](../../Statement/FourierTests.lean#L54), [FourierTests.margin](../../Statement/ScorePrecision.lean#L15), [Transfer.finite](../../Statement/Transfer.lean#L38), [AllCells.bounds and samples](../../Statement/AllCellsTests.lean#L33) |
| Theorem 5, limits and confidence | [Transfer.matching and factor_two](../../Statement/Exponents.lean#L20), [FourierTests.precision_limits](../../Statement/ScorePrecision.lean#L48), [Realization.size_tendsto](../../Statement/RatePaths.lean#L14), [AllCells.path, both_grids and guarantees](../../Statement/AllCellsTests.lean#L83) |
| §6, separate scalar mixture comparison at `722fa9d` | [Gap.sharp_gap](../../Statement/GapRates.lean#L126), [Gap.linear_success and recovery](../../Statement/GapRecovery.lean#L77), [kernel replay](../logs/gap-722fa9d.log) |

The [attempt record](../attempts/W12_tapepaper_01.md) includes replication commands and the independent mathematical audits. No numerical experiment is used.
