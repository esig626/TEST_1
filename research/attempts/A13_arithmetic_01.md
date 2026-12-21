# Independent audit of the estimator and its arithmetic

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [A12](A12_sampling_01.md) · [T16](T16_coord_11.md) · [T17](T17_gain_01.md) · [T18](T18_random_01.md) · [T19](T19_coord_13.md)

## Assignment and history

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A13_arithmetic_01 / A13 |
| Agent and date claimed | arithmetic, 2026-12-21 |
| Starting revision | `8a48bab701a3ce0fde6191a5509921bce5ce5c7718bdf33f7e3d1b2f4483b2e3`, published at `53eb7e8` |
| Question | Independently reconstruct the sampled risk and its numerical budgets. Check the exact gain comparisons, rational updates, inverse cumulative lookup and capped probabilities. |
| Dependencies | Frozen [experiment](../../Statement.lean), [F1](F1_formal_01.md), [C1](C1_cert_01.md), [P1](P1_coord_01.md), [X2](X2_coord_02.md) and the sampling chain reviewed by [A10](A10_online_01.md) and [A12](A12_sampling_01.md). The coordinator owns builds, axiom audits and kernel replays. |

| 2026-12-21 revision | Challenge | Disposition |
| --- | --- | --- |
| `4553e73` | Cumulative errors can destroy monotonicity or create overlap on the wrong support. Opposite orientations need not agree. | The correction, summation before normalization and separate zero case address these failures. |
| `bcc3188` | Check all factors of $M,n,Q$ and powers in the cutoff and horizon against the original risk. | Sufficient. Real replies and a fixed oracle are distinct from a bounded-bit implementation. |
| `8287f10`, `bdef00b` | Zero weighted norm, signs before powering, $Q=1$, tick cap, implicit repeated computation | No objection to the gain identities. Polynomial cost requires sharing intermediate values. |
| `8a48bab`, `1b69401`, `e5f3b06` | Zero increments, empty tapes, adaptive conditioning, cost of clearing rational denominators | Exact counts and tree deficit hold. Conditioning an entire run on avoiding a flag can bias it. |
| `9bf3ff1`, `19a2407` | Growth of the unreduced sum, last division, and distinction between ideal and capped probabilities | The size bound includes the final factor $N$. The conjunction preserves the ideal-draw qualification. |

## Claims

Each entry remains a **sketch** in this audit. The code below is a diagnostic. All experiments have the frozen definition of risk and the full optimized mixture, with one common mixture and both directions and all orders per label.

| ID | Label | Scope of independent assessment |
| --- | --- | --- |
| A13-S | sketch | For every frozen experiment with $A>0$ and the hypotheses of [sampling](../../Statement/Sampling.lean#L93), the ideal repeated draw has probability at most $2/(N\eta^2)$ of failing [good](../../Statement/SamplingRisk.lean#L13). At $A=0$ zero is good. |
| A13-B | sketch | For any distinct pair with one-draw overlap at least $2^{-b}$, $b\in\mathbb N$, and any integer $K>0$, [budget](../../Statement/SamplingBudget.lean#L41) supplies parameters giving ideal failure at most $1/K$ for every fixed admissible prefix function and ordering. |
| A13-G | sketch | For all $M,Q>0$ the integer gains at nonnegative rational vectors and rational simplex points agree with the real rounded map. The transition, path, operand and trace bounds in [GainGuarantees](../../Statement/GainGuarantees.lean#L11) and the exact average for positive horizons in [AverageGuarantees](../../Statement/GainAverage.lean#L116) hold. |
| A13-R | sketch | For all nonnegative integer frequencies with positive total, widths and caps in [Guarantees](../../Statement/RandomResult.lean#L10), the accepted probabilities are exact after single-step conditioning when the cap is positive. For any depth-$H$ tree with local missing mass at most $\delta$ and dominated subweights, a unit-interval test loses at most $H\delta$. |
| A13-C | sketch | With fixed dyadic one-observation replies, efficient radix order, a scale or zero certificate and independent fair bits, a shared integer computation as described below is polynomial in $n,M,b,K$ outside the oracle. The joint declarations do not certify an executable implementation or its cost. |

## A13-S. Independent reconstruction

Write $\mu=M^{-1}\sum_i R_i$, $r=e_n^\star$, $p=M+2$, $Z$ for the vector of product likelihoods and
$$
H(z)=\sum_{i<j}\min(z_i,z_j),\quad
D_w(z)=\sum_i w_i z_i-\|(w_i z_i)_i\|_p,\quad
h_w(z)=D_w(z)/H(z)
$$
with ratio zero when $H=0$. Put $A=\mathbb E_{\mu^n}H(Z)$, $T_w=\mathbb E_{\mu^n}D_w(Z)$ and $T=\sup_w T_w$. This is the Fourier score by the integrated power identity. The norm dominates the term for a largest unweighted coordinate and is at most the weighted sum. Thus $0\le D_w\le H$ including zero coordinates and $Hh_w=D_w$. The dual maximum gives $T_w\le r\le A$. Each pair overlap is at most $2r$ by comparing the two labels' error probabilities for any single decision rule and taking the infimum. Thus $A\le M(M-1)r$. If all letter overlaps are zero then all sample overlaps vanish, $A=r=T=0$, and zero is approved. Corrected mass can be positive in this case. For disjoint point masses and $d=0$, even an exact cumulative function with positive shift adds weight to the double-positive digit tuple.

**One draw.** The true encoder pushes $\mu$ to a finite vector of letter probabilities $q$ on $C=(d+2)^M$ slots, once for each chosen ordering. Each tuple of $n$ indices determines a measurable rectangle of product mass. After decoding and multiplying coordinates, this gives the rounded product law for every test. No measurability assumption on a vector test is needed because the range is finite. For fixed raw replies $a_j=F(j)+e_j$ to the true cumulative function with $|e_j|\le\delta$ and exact endpoints,
$$
\widehat q_i=\frac{q_i+2\delta+e_{i+1}-e_i}{1+2C\delta}.
$$
The added terms are nonnegative with sum $2C\delta$. This is a convex mixture retaining the true law with coefficient $(1+2C\delta)^{-1}$, also when $\delta=0$. The signed error on a test bounded by $B$ in absolute value is at most $2B(1-(1+2C\delta)^{-n})\le4BnC\delta$. This recovers the source's looser constant six. The bound must hold on every slot, including impossible true letters.

**Pair weighting.** For each ordered $i\ne j$ integrate $\min(z_i,z_j)f(z)/2$ under that pair's own corrected product law, then sum to get $P(f)$. Give diagonal pairs weight zero. For retained letters the two coordinates are $M\beta^{k_1}, M\beta^{k_2}$ with $0\le k_1,k_2\le d$. Group the corrected masses into increments $m_k$, retaining the missing probability of discarded letters as a deficit. The coefficient table of $(\sum_k m_k X^{k_1}Y^{k_2})^t$ is supported on $[0,td]^2$. With $T_t(s)$ denoting a coefficient, a positive endpoint permits backward choices of $k$ with mass $m_k T_{t-1}(s-k)/T_t(s)$, then a letter in its block with probability $\widehat q_i/m_k$ (here $i$ is its slot). A negative predecessor counts as zero. Multiplying along a compatible path gives exactly the product letter probability divided by $T_n(s)$. Endpoints are weighted by $T_n(s)M^n\min(\beta^{s_1},\beta^{s_2})$. This also handles $\beta=0$ with $0^0=1$ and every dropped path has zero tilt. Zero totals require no choices. Both ordered orientations contribute half their own total. Consequently the vector draw has expectation $P(f)/A'$ for $A'=P(1)>0$, even when two atoms decode identically. A rule depending on the hidden atom would need an additional argument.

**Error scale.** Let $\widetilde Z$ be the rounded vector under the true product law. The mean-law density bound is $M$ almost everywhere. For each coordinate $0\le\widetilde Z_i\le Z_i$ and $\widetilde Z_i\ge\beta^n Z_i-M^n\beta^d$. Indeed retained factors lose a relative factor at most $1-\beta$, and dropping a factor bounds its unrounded product by $M^n\beta^d$. Both $H$ and $D_w$ are coordinatewise nondecreasing and positively homogeneous on the nonnegative orthant. Increasing coordinates by at most $u$ adds at most $M^2u$ to $H$ and at most $u$ to $D_w$, by monotonicity of the norm. These facts give the integrated T12 inequalities directly. Applying the preceding signed error to the tilted tests $1,h_w$ costs at most $6nCM^{n+2}\delta$ in each summed comparison with the true rounded means.

Take $0<\eta\le1$, $440M^3\eta\le1$, $0\le\beta\le1$, $\beta^n\ge1-\eta$, and both $6nCM^{n+2}\delta$ and $M^{n+2}\beta^d$ at most $\eta A$. Then
$$
|A'-A|\le3\eta A,\qquad |P(h_w)-T_w|\le3\eta A.
$$
Thus $A/2\le A'\le2A$. For $F(w)=P(h_w)/A'$ the source allows $10\eta A$ in the second inequality, whence $|A'\sup F-T|\le10\eta A$ without attainment. This comparison is uniform before taking the supremum.

**Fresh draws.** Put $u(w)=(1-\eta)w+\eta\mathbf1/M$, $\alpha=\eta^2/M$ and $G_t=G(w_t,z_t)$. The source assumes global nonnegativity of $G$ and, on every nonnegative vector, $G_i\le M/\eta$ and coordinate error at most $\eta$ from the pulled supporting gains. For any fixed comparator $v$, the supporting inequality, smoothing and rounding give
$$
v\cdot G_t\ge h_{u(v)}(z_t)-\eta\ge h_v(z_t)-2\eta,\qquad
c_t=w_t\cdot G_t\le h_{u(w_t)}(z_t)+\eta.
$$
With uniform start and update proportional to $w_{ti}(1+\alpha G_{ti})$, bound the final log of the total unnormalized weight above by $\alpha\sum c_t$ and below by the $v$-weighted mean of coordinate logs. The latter is at least $-\log M+\alpha(1-\eta)\sum v\cdot G_t$ since $\alpha G_{ti}\le\eta$. As $h_v\le1$, this implies $\sum c_t\ge\sum h_v(z_t)-3N\eta-(\log M)/\alpha$.

Choose $v$ with $F(v)>\sup F-\eta$ before generating the draws. For each of $h_v(z_t)$ and $h_{u(w_t)}(z_t)$ subtract its conditional mean given the past. The sums of centered terms have second moments at most $N$ because distinct terms are orthogonal. Fresh draws are essential, while the two sums need no mutual independence. The respective lower and upper deviations beyond $N\eta$ cost at most $2/(N\eta^2)$ together. Since $\log M\le N\alpha\eta$, outside those deviations the average $z_*=\sum c_t/N$ lies in the **closed** interval $[\sup F-6\eta,\sup F+2\eta]$. The recursion `run` integrates exactly the failure indicator under fresh draws. Its terminal test is bounded by the indicator of leaving this interval because $N>0$.

It follows that $|A'z_*-T|\le22\eta A$. The returned value $y=\max(0,A'z_*-44\eta A')$ satisfies
$$
0\le T-y\le110\eta A\le r/(4M).
$$
In particular the current experiment witnesses the existential [Approved](../../Statement/ScorePrecision.lean#L12). The narrower claim that every approved value has this particular witness is unnecessary. [P1](P1_coord_01.md) gives the other two components of `good`. No predicate checking success on the observed path is supplied.

## A13-B. Parameter audit

Take one pair of distinct labels with letter overlap at least $2^{-b}$. Integrate the product of the single-letter minima, bounded above pointwise by the minimum of the products. The two occurrences of this pair cancel the factor $1/2$ in the ordered sum, giving $A\ge 2^{-bn}$. This argument would fail for a diagonal certificate. Conversely, [C1](C1_cert_01.md) handles all zero off-diagonal letter overlaps. In the positive case the parameters in [SamplingBits](../../Statement/SamplingBits.lean) and [SamplingScale](../../Statement/SamplingScale.lean) are
$$
\begin{aligned}
\ell(m)&=1+\lfloor\log_2 m\rfloor \quad(m>0),\quad \ell(0)=1,\\
Q&=440M^3,\quad \eta=1/Q,\quad J=nQ,\quad\beta=J/(J+1),\\
l&=\ell(Q)+(n+2)\ell(M)+bn,\quad d=Jl,\quad C=(d+2)^M,\\
s&=\ell(6n)+M\ell(d+2)+l,\quad \delta=2^{-s},\\
N&=M^2Q^3+2KQ^2 .
\end{aligned}
$$
Bernoulli's inequality gives $\beta^n\ge1-n/(J+1)\ge1-\eta$ and $(1+1/J)^J\ge2$, so $\beta^d\le2^{-l}$. The two width estimates $2^l\ge QM^{n+2}2^{bn}$ and $2^s\ge6nC\,2^l$ give both required tolerances, including $b=0$. Finally $N\eta^3/M\ge M\ge\log M$ and $2/(N\eta^2)\le1/K$. The ideal error bound at $K=1$ is vacuous. The alternative horizons in A12 and T17 are sufficient too but distinct from the T19 integer formula. In particular T19 has order $M^{11}+KM^6$, including the extra power from bounding $\log M$ by $M$.

## A13-G. Gains and integer lengths

For arbitrary simplex $w$ put $x_i=w_i z_i$, $S=\sum x_i^p$, and $a_i=(x_i/\|x\|_p)^{p-1}$ using zero at a zero norm. Then $a_i\in[0,1]$ and $a\cdot x=\|x\|_p$. Hölder gives $a\cdot x'\le\|x'\|_p$ for every nonnegative $x'$. The raw coefficient $r_i=z_i(1-a_i)/H$ (zero at $H=0$) therefore has $w\cdot r=h_w$ and $v\cdot r\ge h_v$ for every simplex point $v$. For $H>0$, threshold $t$ passes precisely when
$$
z_i-tH\ge0,\qquad z_i^p x_i^{p(p-1)}\le (z_i-tH)^p S^{p-1}.
$$
At $S=0$ only the sign condition remains. For example $w=(1,0,0)$ and $z=(0,2,3)$ give $H=2$, $S=0$. Omitting the sign would accept $t=2$ at the second coordinate, whose gain is one. At $H=0$ the exact test is $t\le0$ including when $M=1$.

Now use $u(w)$ in place of $w$ and $\eta=1/Q$. Nonnegativity and $u(w)\cdot r\le1$ imply $r_i\le MQ$. Round down to $k_i/Q$ with cap $MQ^2$ on $k_i$. The pull map is $(1-\eta)I+\eta\mathbf1\mathbf1^\top/M$, so it preserves order and constant vectors. The pulled error is one-sided and at most $1/Q$, including $Q=1$. At arbitrary signed inputs the natural tick construction and the pull still give nonnegative results, as required by T16.

To avoid confusing the grid depth with the changing weight denominator, write $w_i=a_i'/D$, $z_i=b_i'/E$ with integer numerators and positive integer denominators. Then
$$
X_i=(M(Q-1)a_i'+D)b_i'=MQDE\,u_i(w)z_i,\qquad
Y=\sum_{i\ne j}\min(b_i',b_j')=2EH .
$$
Use $A_i=2Q b_i'$, $B=kY$ and replace $z_i,z_i-tH,x$ in the powered inequality by $A_i,A_i-B,X$ at $t=k/Q$. All scales cancel. Check $B\le A_i$ before natural subtraction and treat $Y=0$ separately. Starting from zero, test one bit at a time from high to low for $h=\ell(MQ^2)$ bits. With $j$ bits left the answer is in $[\mathrm{lo},\mathrm{lo}+2^j)$ by threshold monotonicity, even if a trial exceeds the cap. For $V\ge\max(2,M,Q,D,\max_i b'_i)$ one has $X_i\le V^4$, $Y,A_i\le V^3$, $B<2MQ^2Y$ when $Y>0$ and $B\le V^7$ always. The exponents of $V$ bounding the two powered products are $3p+4p(p-1)=4p^2-p$ and $3p+(4p+1)(p-1)=4p^2-1$. Individual intermediate powers obey the same $4p^2$ cap by the separate base bounds, even when another factor is zero.

The pulled gains are $C_i/(MQ^2)$ with $C_i=M(Q-1)k_i+\sum k_j\le M^2 Q^3$. The exact stage denominator is representable as $D M Q^2$ with numerator $\sum a_i'C_i$. Update $a_i'$ by multiplication by $M^2Q^4+C_i$, which is proportional to $1+\alpha G_i$. Thus $D_t\le M B_0^t$ from the all-ones state, where $B_0=2M^2 Q^4$. Each stage denominator is at most $B_0^{t+1}$. Adding fractions without reduction and dividing by $N>0$ gives a positive denominator at most
$$
N B_0^{N(N+1)/2}\le N B_0^{N^2}.
$$
The numerator is bounded by this actual denominator times $MQ$. For $B_0\le2^L$ both integers fit in $L(N^2+N+1)+1$ bits since $N\le B_0^N$ and $MQ\le B_0$. This checks the running-sum identity by induction on the number of stage fractions, including the initial $0/1$ before averaging. The trajectory theorem quantifies over infinite sequences. Any finite run can be extended by zero vectors with denominator one.

## A13-R. Exact counts and the failure event

With positive common denominator $D$ divisible by every rational weight's reduced denominator, each frequency equals $D$ times its weight. Normalizing its integer prefix by the positive total therefore yields the original categorical law. The product of all denominators witnesses existence, at the price of enumerating the alphabet. For a given integer prefix $P$ with total $T>0$, each $0\le t<T$ belongs to the unique interval $P(i)\le t<P(i+1)$. The strict upper comparison skips flat portions including leading and trailing zeros. Each bisection halves the remaining index length rounded up. This costs at most $\lceil\log_2 C\rceil$ interior probes in addition to obtaining the total. Threshold multiplicities are exactly the integer frequencies.

Take $U=2^j$ with $T\le U\le2T$, and $R$ blocks of $j$ bits each. There are $(U-T)^R$ rejected tapes and each valid threshold occurs on
$$
\sum_{a=0}^{R-1}(U-T)^aU^{R-1-a}
$$
tapes, classifying by the first accepted block. The formula accounts for unused suffixes. Multiplication by the threshold multiplicities gives the stated counts. The rejection probability is at most $2^{-R}$ including $R=0$, when conditional success is undefined. For $T=1$ the minimal width is zero and a positive cap always succeeds.

For adaptive choices use the unnormalized masses $v_i$ of successful outputs and ideal masses $u_i$. At each node $0\le v_i\le u_i$ and $1-\sum v_i\le\delta$. If the ideal and capped child test values are $I_i,V_i\in[0,1]$, with $0\le I_i-V_i\le(H-1)\delta$, then
$$
0\le\sum_i u_i I_i-\sum_i v_i V_i
=\sum_i (u_i-v_i)I_i+\sum_i v_i(I_i-V_i)\le H\delta .
$$
The leaf test is the indicator of **good**. A flag contributes zero. For example a fair first choice followed by totals 1 and 3 with one trial per node gives survival probability $7/8$ and first-branch probability $4/7$ conditional on survival, instead of $1/2$. Treating all successful paths as an exact joint conditional sample would be incorrect.

For $N$ ideal proposal draws with $H_*=(2n+2)N$ total choices, the corresponding exact frequency tree with fresh local tapes has bad-or-flag probability at most $1/K+H_*2^{-R}$. Taking $R=\lceil\log_2(KH_*)\rceil$ gives at most $2/K$. Arbitrary continuations may fill zero-probability branches. This last application is conditional on the integer representation and tree composition. [T20](T20_counts_01.md) and [T21](T21_coord_14.md) address those obligations.

## A13-C. Cost, scope and recovery

Take a fixed one-draw cumulative oracle under $\mu$, independent of the tape, for **joint** predicates on the $M$ density codes. If only integrals under individual laws are available, average $M$ replies of sufficient precision. Charge evaluation of these predicates and integrals separately, including exact density comparisons at grid boundaries. Request absolute error at most $2^{-s-1}$ and round deterministically to the nearest $2^{-s}$ tick, clip into $[0,1]$ and impose exact endpoints. Answers selected adaptively based on earlier random choices need not determine one such fixed oracle. An arbitrary real function allowed by T19 need not have finite bit cost.

A zero certificate or a promised bound on the nonzero overlap scale remains essential to the stated budget. With a promise that some off-diagonal overlap is at least $2^{-b}$ or all are zero, $O(M^2)$ single-letter overlaps accurate to $2^{-b-2}$ distinguish these cases. If one must also select a witness from the replies, an estimate at least $3\cdot2^{-b-2}$ certifies true overlap at least $2^{-(b+1)}$ and the algorithm may use $b+1$. With a separate zero flag, search on the positive branch by increasing precision until a positive lower endpoint of this kind appears. No upper bound on $b$ follows from $n,M$ alone.

Put $D=d+1$, $S=nd+1$, $I=1+\lceil\log_2 C\rceil$. Choose an efficient radix permutation putting each selected pair first. All retained blocks have length $(d+2)^{M-2}$. Arbitrary permutations in the mathematical theorem can have exponential descriptions. Cache two endpoints per retained block and orientation. The corrected cumulative numerator at slot $j$ is $2^s a_j+2j$, on denominator $D_0=2^s+2C$. It is an integer, but the resulting law need not be dyadic. Consecutive endpoint differences, including those restricted to a block relative to its left endpoint, satisfy T18's exact prefix specification. These differences avoid an enumeration of all $C$ slots.

Forward table numerators use denominator $D_0^t$ and are at most that denominator. For backward choices multiply the increment numerator by the preceding table numerator, so the sum is the current table numerator. A within-block draw uses its increment numerator as total. For a terminal state $s'$, set $a=\max(s'_1,s'_2)$. Its ordered half-weight numerator is the final table numerator times $M^n J^a(J+1)^{nd-a}$ on common denominator $2D_0^n(J+1)^{nd}$. This covers pair choice, terminal choice and $A'$. Total mass is at most $M^{n+2}$. A nonzero decoded product coordinate with exponent sum $a$ has numerator $M^nJ^a(J+1)^{nd-a}$ on $(J+1)^{nd}$. This supplies T17's integer input by accumulating exponents and a zero flag per coordinate. No unbounded real root is evaluated.

With schoolbook arithmetic take the following sufficient word widths up to constant factors, including precision for constructing the final rational $y$,
$$
W=1+n(s+I+\ell(M)+d\ell(J+1))+\ell(K),\quad
L=\ell(2M^2Q^4),\qquad U=p^2(W+NL)+N^2L .
$$
Random generation uses at most $O(H_* RW)$ fair bits. Generate on demand and discard unused suffixes. Fresh independent tapes justify the local counts even though widths depend on past choices. For the non-letter categories prepare ordinary cumulative arrays. Count one memory access and elementary arithmetic on $W$-bit integers at most $O(W^2)$ bit operations each, assuming indexed arrays. Precompute powers up to $nd$, store table layers once and follow one branch per backward step. Store current weights and cache the tick sum, $Y$, $X_i^p$, $(\sum X_i^p)^{p-1}$ and the powered left sides, using binary powering. Summing stage fractions uses the $N^2L$ term. The resulting sufficient bounds outside the oracle are
$$
\begin{aligned}
\text{work }&=O\big(W^2[M^2(n+1)S^2D^2+N(M^2+S^2+n(D^2+M+I+R))]\\
&\hspace{45mm}+NU^2[M^2+M h\log(2p)]\big),\\
\text{memory }&=O\big(W[M^2(n+1)S^2+I]+MU\big)\ \text{bits}.
\end{aligned}
$$
Here $h=\ell(MQ^2)$. Retaining a literal complete tape would add its storage. These bounds concern shared evaluation. For example, recursively recomputing the whole weight history at each score can duplicate work. Similarly the definition of `run` expands all branches and is used for the proof only. Evaluating the flat auxiliary law directly would require $M^2 C^n$ slots even for one proposal expectation.

For fixed $\gamma>0$ let $m=e^{n\gamma}$, $l_*=n\gamma$, and append a subscript $x$ to any parameter computed at $M=\lceil x\rceil$. The estimates hold eventually and count one mean-law integral as one call.

| Quantity | General | Exponential | Linear |
| --- | --- | --- | --- |
| Grid depth | $O(n^2 M^3(b+\log M))$ | $O(n^2m^3(b+n\gamma))$ | $O(n^2 l_*^3(b+\log l_*))$ |
| Prefix precision | $O(I+n(b+\log M)+\log(2n))$ | $O(I_m+n(b+n\gamma)+\log(2n))$ | $O(I_{l_*}+n(b+\log l_*)+\log(2n))$ |
| Steps | $O(M^{11}+KM^6)$ | $O(m^{11}+Km^6)$ | $O(l_*^{11}+Kl_*^6)$ |
| Prefix integrals | $O(M^2D^2+Nn I)$ | $O(m^2D_m^2+N_m n I_m)$ | $O(l_*^2 D_{l_*}^2+N_{l_*} n I_{l_*})$ |
| Stored convolution entries | $O(M^2(n+1)S^2)$ | $O(m^2(n+1)S_m^2)$ | $O(l_*^2(n+1)S_{l_*}^2)$ |
| Simplex variables, constraints | $M,M+1$ | $\lceil m\rceil,\lceil m\rceil+1$ | $\lceil l_*\rceil,\lceil l_*\rceil+1$ |
| Work and memory outside oracle | Polynomial in $n,M,b,K$ | $\exp(O(n\gamma))$ times a polynomial in $n,b,K$ | Polynomial in $n,b,K$ |

The costs depend on the numerical values of $b$ and $K$. The explicit tables grow with $n$ at fixed $M$. The bounded analytical comparator is X2. The sampling theorem alone gives no deterministic guarantee at the prescribed precision and no cost for evaluating arbitrary one-observation integrals. No general impossibility claim is supported.

## Four tests and sample sets

Use one arbitrary array indexed by $(n,M)$ for all rates, skipping invalid initial linear cells. Write $B$ for the fully optimized mixture. The last column assumes good output in the stated cell for finite inequalities and eventually on each path for asymptotic assertions.

| Test | Full mixture compared with $r$ | Estimator compared with $B,r$ |
| --- | --- | --- |
| Finite | $1-\sqrt{1-r}\le B\le r$ by F1 | Same sandwich for $y$. In particular $1-\sqrt{1-B}\le y\le2B-B^2$. |
| Error exponent | Both lower and upper limits agree with $r$ on each grid. | Same for both limits, separately under exponential and linear growth. Zero risks force $y=B=0$, and positive risks give $y,B\ge r/2$. |
| Success exponent | [I3](I3_formal_02.md) exhibits a factor-two gap under exponential growth. Under linear growth both limits are zero. | $1-r\le1-y\le3(1-r)$ gives equality with $r$'s success exponents for both limits on the exponential grid. Both limits vanish on the linear grid by $1-r\ge1/M$. |
| Endpoint sets | Both rate sets including boundary membership agree with those for $r$ on the exponential grid and separately on the linear grid. | The finite sandwich gives both equivalences for each positive rate on each grid, including boundary rates. No interval assumption is needed. |

The fixed-cell probability does not imply those simultaneous conclusions. On one probability space with one run per cell, one sufficient choice for the capped calculation at total tolerance $0<\xi<1$ is $K=\lceil 2n(n+1)M(M+1)/\xi\rceil$. A union bound gives validity in every cell with probability at least $1-\xi$, and the summable tail gives eventual validity almost surely along all rates simultaneously. Independence across cells is unnecessary.

On a good cell $y\le r\le2y-y^2$. For $\varepsilon\in(0,1)$ the set $r\le\varepsilon$ contains the cells with $y\le1-\sqrt{1-\varepsilon}$ and is contained in those with $y\le\varepsilon$. The set $r\ge1-\varepsilon$ contains the cells with $y\ge1-\varepsilon$ and is contained in those with $y\ge1-\sqrt{\varepsilon}$. These inclusions apply on both grids even for empty sets. They neither decide every equality case nor imply monotonicity after a first qualifying sample size.

## Primary comparisons

* [Saad, Freer, Rinard and Mansinghka, §4, Algorithm 3](https://arxiv.org/pdf/2003.03830#page=5) give the uncapped dyadic rejection sampler with strictly upper cumulative lookup. This is an exact precedent for that operation. The finite cap counts and treatment of adaptive failure follow by counting and induction. No entropy optimality claim is needed.
* [Cesa-Bianchi, Mansour and Stoltz, Lemma 2 and equations (6)–(7)](https://arxiv.org/pdf/math/0602629#page=8) give the product-update reward comparison. Averaging over $v$ and using $\alpha G_i^2\le\eta G_i$ gives the regret step here. The normalized supporting gains, integer threshold comparison and probability transfer are separate calculations.
* [Heng, Jacob and Ju, Appendix A, equations (8)–(11)](https://arxiv.org/pdf/2012.03103#page=9) give the scalar Bernoulli sum recurrence and conditional sampling ratios. T14 uses the analogous argument for two exponents, discarded letters and a tilted random endpoint.
* [Bhattacharyya et al., Theorem 5, Definition 7 and Remark 12](https://arxiv.org/pdf/2502.10527#page=4) approximate the similarity of two product laws specified through components, including scaled products. That result cannot by itself provide the joint decoded vector for every simplex weight or the cost of the required cumulative oracle. I make no claim of priority for the combined estimator.

## Independent exact diagnostics

The first loop independently brackets $\|x\|_p$ between adjacent multiples of $2^{-100}$ using rational arithmetic. Both endpoint gains fall inside a single tick interval in every case. It also checks the powered comparison sizes, exact cost and normalized next state, including zero weights and $M=1$. The second output line gives the terminal state denominator's bit length and total stage cost for a four-step path, followed by the bit lengths of the unreduced average numerator and denominator. The tape loop exhausts all integer vectors of lengths one through four with totals one through five and caps zero through three. The third line gives the number of laws, then the two-step example's failure probability and conditional branch probability. The next three rows give $d,s,N,R$ and check the cutoffs and both error budgets.

Finally take two coincident labels, $n=1$, exact unshifted replies ($\delta=0$ in T16), $Q=3520$, $\beta=Q/(Q+1)$ and the first displayed depth. The encoder always gives the same vector $(v,v)$ with $v=2\beta^k$. By homogeneity the ticks equal those at $(1,1)$. The equal weights persist for every step, so one transition determines the entire average for any positive horizon. Here $A'=v$ and $r=1/2$. The last line gives $k$, the exact cost and the floor of $10^6 y$. The test compares squared rational values and avoids floating-point square roots. T19 itself fixes a positive shift, so this last diagnostic exercises the general T16 type.

```sh
python3 - <<'PY'
from fractions import Fraction as F
from itertools import product, combinations, accumulate
from collections import Counter
from math import prod

def enclose(x, p):
    if not any(x):
        return F(0), F(0)
    U = 2**100
    y = sum(v**p for v in x) * U**p
    lo, hi = 0, 1 + int(U*sum(x))
    while hi-lo > 1:
        m = (hi+lo)//2
        if m**p <= y:
            lo = m
        else:
            hi = m
    assert lo > 0 and lo**p <= y < hi**p
    return F(lo,U), F(lo+(lo**p < y),U)

def audit(a,b,Q,e):
    M, p, d = len(a), len(a)+2, sum(a)
    w = [F(j,d) for j in a]
    z = [F(j,e) for j in b]
    H = sum(min(v,t) for v,t in combinations(z,2))
    u = [(1-F(1,Q))*j+F(1,Q*M) for j in w]
    x = [v*t for v,t in zip(u,z)]
    L, U = enclose(x,p)
    X = [(M*(Q-1)*j+d)*k for j,k in zip(a,b)]
    Y = sum(min(v,t) for i,v in enumerate(b) for j,t in enumerate(b) if i!=j)
    S = sum(j**p for j in X)
    V = max(2,M,Q,d,*b)
    assert Y == 2*e*H and Y <= V**3 and S <= V**(4*p+1)
    ticks = []
    for i in range(M):
        A = 2*Q*b[i]
        k = 0
        for h in reversed(range((M*Q**2).bit_length())):
            m = k+2**h
            B = m*Y
            left = A**p * X[i]**(p*(p-1))
            right = max(A-B,0)**p * S**(p-1)
            assert B <= V**7 and max(left,right) <= V**(4*p**2)
            if Y and B <= A and left <= right:
                k = m
        def g(t):
            return z[i]*(1-(x[i]/t)**(p-1))/H if H else F(0)
        assert k <= Q*g(L) <= Q*g(U) < k+1 and k <= M*Q**2
        ticks.append(k)
    C = [M*(Q-1)*k+sum(ticks) for k in ticks]
    G = [F(j,M*Q**2) for j in C]
    cost = sum(j*k for j,k in zip(w,G))
    assert cost == sum(j*F(k,Q) for j,k in zip(u,ticks))
    assert cost == F(sum(j*k for j,k in zip(a,C)),d*M*Q**2)
    out = [j*(M**2*Q**4+k) for j,k in zip(a,C)]
    assert 0 < sum(out) <= 2*d*M**2*Q**4
    assert [F(j,sum(out)) for j in out] == [
        v*(1+g/(M*Q**2))/(1+cost/(M*Q**2)) for v,g in zip(w,G)]
    return out,cost

num = 0
for M in (1,2,3):
    for a in product(range(3),repeat=M):
        if not any(a):
            continue
        for b in product((0,1,7),repeat=M):
            for Q in (1,5,440*M**3):
                audit(a,b,Q,11)
                num += 1
print(num)
a, total, num, den = [1]*3, F(0), 0, 1
for t,b in enumerate([(0,0,1),(1,2,3),(0,5,1),(4,4,4)]):
    D = sum(a)*3*7**2
    a, z = audit(a,b,7,2**t)
    assert (D*z).denominator == 1
    num, den = num*D+den*int(D*z), den*D
    total += z
assert F(num,4*den) == total/4
assert 0 < den <= (2*3**2*7**4)**16 and num <= 4*den*3*7
print(sum(a).bit_length(),total,num.bit_length(),(4*den).bit_length())

def tally(w,R):
    P = list(accumulate(w,initial=0))
    c,T = len(w),P[-1]
    D = 1 << (T-1).bit_length()
    counts = Counter()
    for tape in product(range(D),repeat=R):
        t = next((x for x in tape if x<T),None)
        if t is None:
            counts[None] += 1
            continue
        l,r,h = 0,c,0
        while r-l>1:
            m = (l+r)//2
            h += 1
            if t<P[m]:
                r = m
            else:
                l = m
        assert h <= (c-1).bit_length() and P[l] <= t < P[r]
        counts[l] += 1
    assert counts[None] == (D-T)**R and counts[None]*2**R <= D**R
    accepted = D**R - counts[None]
    assert all(counts[i]*T == accepted*v for i,v in enumerate(w))
    return [F(counts[i],D**R) for i in range(c)]

laws = 0
for c in range(1,5):
    for w in product(range(6),repeat=c):
        if 1 <= sum(w) <= 5:
            for R in range(4):
                tally(w,R)
            laws += 1
root = tally([1,1],1)
child = [tally(w,1) for w in ([1],[1,2])]
success = [x*sum(y) for x,y in zip(root,child)]
print(laws,1-sum(success),success[0]/sum(success))

for n,M,b,K in [(1,2,0,7),(2,2,1,19),(3,3,3,100)]:
    Q = 440*M**3
    J = n*Q
    l = Q.bit_length() + M.bit_length()*(n+2) + b*n
    d = J*l
    C = (d+2)**M
    s = (6*n).bit_length() + M*(d+2).bit_length() + l
    N = M**2*Q**3 + 2*K*Q**2
    H = (2*n+2)*N
    R = (K*H-1).bit_length()
    assert 2*J**J <= (J+1)**J and F(J,J+1)**n >= 1-F(1,Q)
    assert Q*M**(n+2)*2**(b*n) <= 2**l
    assert 6*n*C*Q*M**(n+2)*2**(b*n) <= 2**s
    assert F(2*Q**2,N)+F(H,2**R) <= F(2,K)
    print(d,s,N,R)

Q = 3520
lo,hi = 0,Q
while hi-lo > 1:
    k = (lo+hi)//2
    if 2*Q**k <= (Q+1)**k:
        hi = k
    else:
        lo = k
v = 2*F(Q,Q+1)**hi
assert v <= 1 < v*F(Q+1,Q)
a,g = audit([1,1],[1,1],Q,1)
assert a[0] == a[1]
y = v*(g-F(44,Q))
assert 0 < y <= F(1,2) and (1-y)**2 <= F(1,2)
print(hi,g,int(y*10**6))
PY
```

Python 3.14.10, exit 0.

```text
2340
60 100904/176645 121 124
205 1/8 4/7
63360 53 174630297600 43
154880 62 174927667200 45
1176120 101 15118316928000 54
2441 713/1760 392527
```

## Formal verification

The source review covers these exact types. Each command is `bash scripts/verify.sh theorem Statement.X MinimaxTesting.Y` with the corresponding $X,Y$ and the [pinned versions](../ENVIRONMENT.md). The coordinator handles compilation, transitive axiom lists, both kernel verdicts, logs and exits. No independent Lean job was run for A13. Those verification fields are pending here. The two joint rows cover the main audit targets. A13-C, the simultaneous array statement and the diagnostics are outside their scope.

| Claim | Exact Lean type | Revision | X | Y |
| --- | --- | --- | --- | --- |
| A13-S | [Zero branch](../../Statement/PairSampler.lean#L13) | `4c73fef` | PairSampler | Prefix.zero_mass |
| A13-S | [Positive branch](../../Statement/PairSampler.lean#L28) | `4c73fef` | PairSampler | Prefix.sampler |
| A13-S | [Joint finite law and estimator](../../Statement/Sampling.lean#L14) | `4553e73` | Sampling | sampling |
| A13-B | [Width](../../Statement/SamplingBits.lean#L13) | `dfcd81b` | SamplingBits | Prefix.width_bounds |
| A13-B | [Level depth](../../Statement/SamplingBits.lean#L33) | `dfcd81b` | SamplingBits | Prefix.level_bits |
| A13-B | [CDF precision](../../Statement/SamplingBits.lean#L44) | `dfcd81b` | SamplingBits | Prefix.answer_bits |
| A13-B | [Grid](../../Statement/SamplingBits.lean#L59) | `dfcd81b` | SamplingBits | Prefix.grid_bits |
| A13-B | [Lower scale](../../Statement/SamplingScale.lean#L13) | `bcc3188` | SamplingScale | Prefix.scale_lower |
| A13-B | [No pair](../../Statement/SamplingScale.lean#L35) | `bcc3188` | SamplingScale | Prefix.no_pair |
| A13-B | [Horizon](../../Statement/SamplingScale.lean#L44) | `bcc3188` | SamplingScale | Prefix.steps_bound |
| A13-B | [Estimator budget](../../Statement/SamplingBudget.lean#L41) | `bcc3188` | SamplingBudget | Prefix.budget |
| A13-G | [Gains, update, sizes, trace](../../Statement/GainGuarantees.lean#L11) | `bdef00b` | GainGuarantees | MW.rationalGain |
| A13-G | [Average and size](../../Statement/GainAverage.lean#L116) | `9bf3ff1` | GainAverage | MW.averageGain |
| A13-R | [Adaptive tree](../../Statement/RandomTree.lean#L72) | `8a48bab` | RandomTree | Random.tree_bound |
| A13-R | [Rational inputs](../../Statement/RandomRational.lean#L27) | `1b69401` | RandomRational | Random.rational |
| A13-R | [Frequencies, tapes and tree](../../Statement/RandomResult.lean#L10) | `e5f3b06` | RandomResult | Random.guarantees |
| A13-B/G/R | [Joint arithmetic and ideal law](../../Statement/Arithmetic.lean#L16) | `19a2407` | Arithmetic | arithmetic |

## Outcome

No unresolved mathematical objection to the stated conditional targets at `4553e73` and `19a2407`. The latter combines the gain, average, discrete sampling, width, zero branch and ideal-law conclusions as separate conjuncts. The $1/K$ probability concerns the ideal draw. It does not count flags, certify an observed answer or cover oracle implementation costs. Continue from `19a2407` with the integer representation in [T20](T20_counts_01.md) and the capped composition in [T21](T21_coord_14.md). The larger question stays open.
