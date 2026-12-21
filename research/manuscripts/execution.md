# An integer estimator for the Fourier bound on minimax error

## Abstract

A joint density grid for $M$ laws has $(d+2)^M$ possible codes for one observation. We show how to estimate the order $M+2$ Fourier bound without storing a probability for every code. For each ordered pair of labels we store a convolution in two exponents. Prefix probabilities recover the rest of a sampled code by bisection. An integer optimizer then uses all $M$ coordinates. Given a positive overlap scale and fixed one-observation replies, the program returns a completed, accurate fraction except on a set of fair tapes of probability at most $2/K$. We give its error relative to the Fourier score of the supplied experiment. A second guarantee bounds the charged work on **every** tape, including those on which sampling stops early. The cost of computing the requested integrals is external.

## 1. Experiment and accuracy

Fix $n\ge1$, $M\ge2$ and probability laws $R_i$ on any common measurable space. Under the unknown label $i$, observations have law $R_i^{\otimes n}$. Use the [frozen risk](../../Statement.lean#L28-L75)

$$
r=e_n^\star=\inf_\kappa\max_i\sum_{j\ne i}\int \kappa_j\,dR_i^{\otimes n},
\qquad S=1-r.
$$

One measurable rule $\kappa$ must take values in the probability simplex at every sample. Write $B_{\rm mix}$ for the [full mixture converse](../../Statement.lean#L85-L118). This retains the entire closed simplex for one common mixture of product laws, all orders above one and both directions separately for each label. The forward and reverse terms at infinite divergence are respectively zero and $-\infty$ for positive candidate error.

Let $\mu=M^{-1}\sum_iR_i$ and $f_i=dR_i/d\mu$. The mean law dominates every component. The [Fourier score](fourier.md#theorem-1-finite-comparisons) $T$ for this experiment and this $\mu$ has the following identity. For $p=M+2$, write

$$
G_w(z)=w\cdot z-\|(w_i z_i)_i\|_p,\qquad
x_i=\prod_{t=1}^n f_i(X_t),\qquad
T_w=\mathbb E_{\mu^{\otimes n}}G_w(x),\qquad
T=\sup_{w\in\Delta_M}T_w .
$$

The product expectation is used in the proof. The program asks only for probabilities defined on one observation.

**Active input.** Take integers $b\ge0$, $K\ge1$ and $Q\ge440M^3$. Assume some distinct $i,j$ satisfy

$$
o_{ij}:=\int\min(f_i,f_j)\,d\mu\ \ge 2^{-b}.
\tag{1}
$$

The proof uses the witnessing pair. The program uses $b$ and processes all ordered pairs. Fix replies as in §2 before drawing random bits. The parameter $K$ controls failure probability and $Q$ controls accuracy.

**Theorem 1 (completed output).** Under these assumptions the integer program of §§2–3 returns either an abort flag or a pair of nonnegative integers with positive denominator. On a subset of the uniform tapes of probability at least $1-2/K$ it returns a pair whose ratio $y$ satisfies

$$
0\le T-y\le
\min\left\{\frac{110M^2}{Q}r,\ \frac{220M^2}{Q}T,\ \frac{r}{4M}\right\}.
\tag{2}
$$

On the same set,

$$
\begin{aligned}
1-\sqrt S&\le y\le r, &
\left(1-\frac{1}{M+2}-\frac1{4M}\right)r&\le y,\\
1-\sqrt{1-B_{\rm mix}}&\le y\le 1-(1-B_{\rm mix})^2, &
S&\le 1-y\le \tfrac94 S .
\end{aligned}
\tag{3}
$$

An abort and an inaccurate completion both count against the allowance. Completion alone supplies no test of membership in this set. The probability bound is informative for $K>2$. The tape randomizes evaluation of $T$ independently of the testing problem. Equation (2) targets the supplied experiment directly, strengthening the existential approval condition used in [the finite tape result](tapes.md#1-the-experiment-and-the-report).

## 2. From one observation to a sampled word

### Grid and access

Let $\ell(t)=1+\lfloor\log_2 t\rfloor$ for positive integers and $\ell(0)=1$. Define

$$
\begin{aligned}
\eta&=1/Q,& J&=nQ,& \beta&=J/(J+1),\\
u&=\ell(Q)+(n+2)\ell(M)+bn,& d&=Ju,& C&=(d+2)^M,\\
h&=M\ell(d+2),& s&=\ell(6n)+h+u,& D&=2^s+2C .
\end{aligned}
$$

For each $f_i$ take digit $k+1$ at the first $k=0,\ldots,d$ with $M\beta^k\le f_i$, or digit zero if no threshold qualifies. The corresponding decoded values are $M\beta^k$ and zero. Equality at a threshold matters for atomic laws. Use base $d+2$ and positions numbered from zero at the least significant digit. For $\lambda=(i,j)$ with $i\ne j$ put $i,j$ in positions $M-1,M-2$ respectively. Assign the remaining labels in increasing order to positions $0,\ldots,M-3$. Write $g_\lambda$ for the resulting code.

A query gives $\lambda$ and a prefix index $0\le a\le C$ on this grid. The fixed reply function supplies an integer $A_\lambda(a)\in[0,2^s]$ with

$$
\left|2^{-s}A_\lambda(a)-\mu\{g_\lambda(X)<a\}\right|\le2^{-s},
\qquad A_\lambda(0)=0,\quad A_\lambda(C)=2^s .
\tag{4}
$$

This event concerns the **joint** vector of densities at one observation. The orders can receive different approximations. Repeated requests for the same pair and index get the same answer, even when the queried index depends on earlier random draws. The formal premise also requires close real replies with exact endpoints on the diagonal, where positions follow the ordinary label order. One may take the exact prefix there. The program skips those calls. Such reply functions exist for every experiment by rounding. Existence gives no procedure for computing the integrals. The integer interface supplies the numerator directly.

### Shared tables

Suppress $\lambda$. Correct the prefix and define the slot law by

$$
P_a=A_\lambda(a)+2a,\qquad c_a=P_{a+1}-P_a,\qquad v_a=c_a/D\quad(0\le a<C).
$$

Adjacent uncorrected numerators can decrease by at most two by (4). Thus $c_a\ge0$ and $\sum_a c_a=D$, even when replies are nonmonotone. The corrected law is rational and may have a non-dyadic denominator.

For a word $\xi$ of $n$ codes in order $\lambda$, let $z=z_\lambda(\xi)$ be the vector of coordinatewise products of decoded values. The [proposal](sampling.md#3-sampling-the-proposal-by-two-exponent-sums) assigns unnormalized mass

$$
\tfrac12\min(z_i,z_j)\prod_{t=1}^n v_{\xi_t}
\tag{5}
$$

to $(\lambda,\xi)$ for $i\ne j$, and zero on the diagonal. Denote its total by $A'$. In (5), $v$ depends on $\lambda$.

Retain increments $k=(k_1,k_2)\in\{0,\ldots,d\}^2$ corresponding to the pair of nonzero digits $(k_1+1,k_2+1)$. All other letters give zero minimum in (5). Each increment has a consecutive block $[l_k,l_k+L_0)$ with

$$
L_0=(d+2)^{M-2},\qquad l_k=L_0\big((d+2)(k_1+1)+k_2+1\big).
$$

Cache the two corrected endpoints and their difference $m_k=P_{l_k+L_0}-P_{l_k}$. Store all rows of the integer convolution on the square $\{0,\ldots,nd\}^2$,

$$
F_0(a)=\mathbf1_{\{a=(0,0)\}},\qquad
F_{t+1}(a)=\sum_k m_k F_t(a-k)\qquad(0\le t<n).
\tag{6}
$$

Use zero outside the square, including negative coordinates. Induction shows that $F_t(a)/D^t$ is the mass of retained words with exponent sum $a$. Each row has total at most $D^t$.

Build the shared factors $Z_j=M^n J^j(J+1)^{nd-j}$ for $0\le j\le nd$. Form the terminal weights and totals

$$
I_\lambda(a)=F_n(a)\min(Z_{a_1},Z_{a_2}),\qquad
T_\lambda=\sum_a I_\lambda(a),\qquad
T_0=\sum_\lambda T_\lambda
$$

with $T_\lambda=0$ on the diagonal. Put $E_0=(J+1)^{nd}$ and $W=D^nE_0$. The minimum uses the larger accumulated exponent since $\beta<1$. The two selected products at $a$ are $Z_{a_1}/E_0$ and $Z_{a_2}/E_0$. Hence $T_0=2WA'$. These tables are built once.

### Four kinds of integer row

At each stage choose successively from the rows below, using weights proportional to their entries in the ideal procedure. Iterate the last two rows from time $t+1=n$ down to time one.

| Choice | Integer entry | Row total |
| --- | --- | --- |
| Ordered pair $\lambda$ | $T_\lambda$ | $T_0$ |
| Terminal state $a$ | $I_\lambda(a)$ | $T_\lambda$ |
| Increment $k$ from $a$ at time $t+1$ | $m_k F_t(a-k)$ | $F_{t+1}(a)$ |
| Letter $j$ in the selected block | $c_j$ | $m_k$ |

Record the letter and move to $a-k$. Positive choices give a positive total at the next row. Multiplying the row probabilities cancels the $m_k$ and the intermediate $F_t$ factors by (6). The resulting mass is (5) divided by $A'$. Only two coordinates enter (6), yet the letter choice recovers all coordinates used in §3.

The first three rows have lengths $M^2$, $V=(nd+1)^2$ and $U=(d+1)^2$ respectively. Each uses [lexicographic order](../../Statement/ShortDraw.lean) on the pair of indices, with the second coordinate varying fastest. The [search](../../Statement/RandomLookup.lean#L47) and [block search](../../Statement/Interval.lean#L47) both use midpoint $\lfloor(l+r)/2\rfloor$ for integer endpoints $l,r$. To sample a letter with accepted threshold $0\le t'<m_k$, bisect the block for the unique $j$ with

$$
P_j-P_{l_k}\le t'<P_{j+1}-P_{l_k}.
$$

A probe at $a$ uses $A_\lambda(a)+2a-P_{l_k}$. The endpoints are cached. The strict upper inequality skips plateaus, and each probe at an interior midpoint reduces the remaining width to at most its rounded-up half. The search agrees with inversion on the entire alphabet with zero weight outside the block. It needs at most $\lceil\log_2 L_0\rceil\le(M-2)\ell(d+2)$ new replies, zero when $M=2$.

### Finite tapes

Use

$$
\begin{aligned}
N&=M^2Q^3+2KQ^2,& H&=N(2n+2),& R&=\ell(KH),\\
B&=1+n(s+2+h)+nd\,\ell(J+1)+(n+2)\ell(M).
\end{aligned}
$$

The $N$ stages have at most $H$ row choices. Each positive row total $m$ is at most $2^B$. Indeed the letter and increment bounds are $D$ and $D^{t+1}$, the terminal total is at most $WM^n$, and the pool total is at most $2WM^{n+2}$. Use $D\le2^{s+2+h}$ to obtain the common bound. Subtotals of each nonnegative row obey the same bound. Allow **$B+1$ bits** for a stored total under this non-strict bound.

Reserve $R$ blocks of $B$ independent fair bits for each row. For a total $m$ use the first $a=\lceil\log_2 m\rceil$ bits per trial as a uniform integer below $2^a$, with the [first bit least significant](../../Statement/RandomBlocks.lean#L31). Accept the first integer strictly below $m$ and invert the cumulative weights. When $m=1$ the empty prefix suffices. Exhaustion aborts the run before lookup. The sample space contains exactly $2^{HBR}$ tapes, including unused bits. The rejection and strict inversion rule appears in [Saad, Freer, Rinard and Mansinghka, §4, Algorithm 3](https://arxiv.org/pdf/2003.03830#page=5). Here we cap the trials and query the letter prefix only inside the selected block.

## 3. Integer optimization and payout

For a letter $j$, the digit of label $i$ at position $r_i$ is
$\lfloor j/(d+2)^{r_i}\rfloor\bmod(d+2)$. For each coordinate multiply the $n$ factors $M J^k(J+1)^{d-k}$ for digits $k+1$ and zero for digit zero. The vector of products $b_i'$ represents $z_i=b_i'/E_0$. Every partial product, even before a later zero, is at most $M^n E_0$.

Start with weights $a_i=1$ and accumulator $(u_0,u_1)=(0,1)$. At a completed word set

$$
d_0=\sum_i a_i,\qquad X_i=(M(Q-1)a_i+d_0)b_i',\qquad
Y=\sum_{i\ne j}\min(b_i',b_j'),\qquad S_X=\sum_i X_i^p .
$$

The sum in $Y$ uses ordered pairs. For each $i$, find the greatest accepted nonnegative tick $k_i$. When $Y=0$ accept just zero. Otherwise, for candidate $k$ put $A_i=2Qb_i'$ and $B_k=kY$. Accept exactly when

$$
B_k\le A_i,\qquad
A_i^p X_i^{p(p-1)}\le (A_i-B_k)_+^p S_X^{p-1}.
\tag{7}
$$

Here $(x)_+=\max(0,x)$. Test candidate bits from high to low in $\ell(MQ^2)$ positions, keeping a bit if the augmented tick is accepted. Put

$$
C_i=M(Q-1)k_i+\sum_j k_j,\qquad
D_0=d_0 M Q^2,\qquad c=\sum_i a_i C_i.
$$

Use the old registers on the right of the simultaneous update

$$
a_i\gets a_i(M^2Q^4+C_i),\qquad
(u_0,u_1)\gets(u_0D_0+u_1c,\ u_1D_0).
\tag{8}
$$

After $N$ updates return the unreduced pair

$$
\boxed{\left(T_0(Qu_0-44Nu_1)_+,\quad 2WNQ u_1\right)} .
\tag{9}
$$

**Why these registers work.** For $w_i=a_i/d_0$, define $v_i=(1-\eta)w_i+\eta/M$ and $L(z)=\sum_{i<j}\min(z_i,z_j)$. The raw gain is

$$
q_i=\frac{z_i}{L(z)}
  \left[1-\left(\frac{v_i z_i}{\|(v_j z_j)_j\|_p}\right)^{p-1}\right]
$$

with gain zero at $L=0$. It is nonnegative, and $v\cdot q=G_v(z)/L(z)\le1$ when $L>0$. Thus $q_i\le MQ$. Clearing denominators in $k/Q\le q_i$ and raising nonnegative sides to power $p$ gives (7), since $Y=2E_0L(z)$ and $X_i=MQd_0E_0v_i z_i$. The ticks form an initial interval ending at $\lfloor Qq_i\rfloor\le MQ^2$. Consequently $\widehat g_i=C_i/(MQ^2)$ approximates $(1-\eta)q_i+(\eta/M)\sum_j q_j$ within $\eta$. This is the [rounded gain calculation](sampling.md#5-rational-gains-and-exact-averaging).

Normalizing (8) gives the multiplicative update with factors $1+(\eta^2/M)\widehat g_i$. The fraction $u_0/u_1$ increases by $c/D_0=w\cdot\widehat g$ at each step. Writing $\bar m=u_0/(Nu_1)$ on completion, (9) therefore represents $y=\max(0,A'\bar m-44\eta A')$. The computation requires no root or real division.

## 4. Proof of Theorem 1

**Approximation before normalization.** Put $A=\mathbb E_{\mu^{\otimes n}}L(x)$. The product of the single-observation minima from (1) is at most the corresponding minimum of products. By independence and the [overlap inequalities](optimizer.md#theorem-1-an-overlap-scale-for-the-power-deficit),

$$
2^{-bn}\le A,\qquad r\le A\le M(M-1)r .
$$

The choices of $u,d,s$ give

$$
\beta^n\ge1-\eta,\qquad
M^{n+2}\beta^d\le\eta A,\qquad
6nCM^{n+2}2^{-s}\le\eta A .
$$

Indeed $\beta^J\le1/2$, $QM^{n+2}2^{-u}\le2^{-bn}$ and $6nC2^{-s}\le2^{-u}$. The first inequality follows from $(1-1/(J+1))^n\ge1-n/(J+1)$.

For the ideal normalized proposal let $F(w)$ be the mean of $G_w(z)/L(z)$ with zero value at $L=0$. The [grid and prefix bounds](sampling.md#lemma-3-uniform-error-before-normalization) give

$$
A/2\le A'\le2A,\qquad |A'F(w)-T_w|\le10\eta A\quad(w\in\Delta_M).
$$

In particular the pool is positive. The comparison uses the separate corrected law in each order. A change of one letter contributes at most $6C2^{-s}$ in the sum of absolute probability differences. Replacing $n$ letters and bounding each of the $M^2$ tilted integrands by $M^n$ gives the last error budget above. This is why the large code count enters the precision even though it does not occur as a table dimension.

**Ideal draws.** Let $F_*=\sup_w F(w)$. The [online estimate](optimizer.md#theorem-3-one-fresh-draw-per-update) applies to independent draws from (5) normalized by $A'$. The step size $\alpha=\eta^2/M$ satisfies $\log M\le N\alpha\eta$ and §3 gives the required uniform gain bounds. The probability that $\bar m$ falls outside $[F_*-6\eta,F_*+2\eta]$ is at most $2/(N\eta^2)\le1/K$. The multiplicative update uses the potential argument of [Cesa-Bianchi, Mansour and Stoltz, §3, Lemma 2 and equations (6)–(7)](https://arxiv.org/pdf/math/0602629#page=8).

On that interval, taking suprema in the uniform comparison yields

$$
|A'\bar m-T|\le6\eta A'+10\eta A\le22\eta A.
$$

The subtraction $44\eta A'$ covers the possible overshoot. Clipping at zero preserves $y\le T$ and gives $T-y\le110\eta A$. Now $A\le M^2 r$, $r\le2T$ and $440M^3\eta\le1$ prove (2). The experiment itself witnesses approval. By the [finite Fourier bounds](fourier.md#theorem-1-finite-comparisons), $T$ exceeds $1-\sqrt S$ by at least $r\sqrt S/4$, $T\ge(1-1/(M+2))r$ and $1-T\le2S$. Since $S\ge1/M$, the loss $r/(4M)$ fits inside that margin and is at most $S/4$. This proves the risk and success bounds in (3). Combining $1-\sqrt S\le B_{\rm mix}\le r$ with the same bracket for $y$ proves the mixture comparison.

**Capped draws.** At a positive row of total $m$, a branch of weight $w$ has unconditional probability

$$
\frac wm\left[1-(1-m/2^{\lceil\log_2m\rceil})^R\right].
$$

This follows by summing over the first accepted block. The bracket is at least $1-2^{-R}$ and can depend on the history. Splitting the uniform sum over tapes at each visited row leaves a fresh uniform suffix. The interval lookup gives exactly the selected full code, and (8) gives exactly the next weight and accumulated gain. Induction over the letters and then over the stages therefore identifies the program mean of every real test of the accumulated gain, extended by zero on abort, with the [capped recursion](tapes.md). In particular the mass lost from the ideal good event is at most $H2^{-R}$. Thus

$$
\Pr\{\text{abort or inaccurate completion}\}
\le 2Q^2/N+H2^{-R}\le2/K .
$$

No conditioning on successful completion enters this estimate. Positivity of the denominator in (9) follows from (8) on every completed path. The counted version preserves the answers as shown next.

## 5. Charges on every tape

Write $q=M(M-1)$. The counters below concern the prescribed schedule. A call charges access to the returned integer. A short-row summand includes evaluation of its weight. A power with a stored base and exponent $j$ costs $j$ multiplications from one. The schedule takes its scalar parameters and exponents as supplied. We describe the indexed arithmetic assumptions in §6.

**Preparation.** The exact forward counters are

$$
c_0=2qU\quad\text{endpoint calls},\qquad
w_0=q\big(3U+(n+1)V\big)\quad\text{cache writes},\qquad
v_0=qnVU\quad\text{summands}.
$$

Each retained increment has two endpoints and a difference. Every padded state takes $U$ terms per new row, including guarded zero terms. Charge two operations per summand. The shared powers, terminal products and sums add

$$
m_0=2nd+n+2(nd+1)+qV\quad\text{multiplications},\qquad
a_0=qV+M^2\quad\text{additions}.
$$

The first $2nd+n$ multiplications form powers of $J,J+1,M$. Each scale takes two more. Each terminal cell takes one product and one accumulation. The final sum includes the diagonal zeros. The separate scale charge $z_0=M+s+n+nd+5$ forms $C,2^s,D,W$ by repeated multiplication and five scalar operations. Initialize the $M$ weights once.

**One draw.** A short row of length $v$ charges a prefix of length $j$ as $j$ summands on every occurrence. The total is read for the width check and again for sampling if that check passes. At most $\lceil\log_2v\rceil$ midpoint prefixes follow. With $\sigma(v)=v(2+\ell(v))$, the sampling charge per stage is bounded by

$$
\mathrm{draw}=\sigma(M^2)+\sigma(V)+n\sigma(U)+nh+(2n+2)(R+1).
$$

Here $nh$ covers interior bisections and the last term covers the actual trials and one width test per visited row. Interior calls also count separately as oracle accesses. For the actual count $j_*$ of such calls over all stages, including any aborted stage,

$$
c_0+j_*\le \mathrm{calls}:=2qU+Nn(M-2)\ell(d+2).
\tag{10}
$$

**One completed word.** Recomputing a digit at position $r_i$ costs $r_i+14$ units including division and remainder. Computing its factor costs $d+6$ including evaluation of the nonzero alternative even at digit zero. Charge one more multiplication for the running product. Thus $\mathrm{decode}=Mn(d+M+20)$ suffices.

For the register step the exact charges for a trial, a tick search, one $C_i$ and one update are respectively

$$
\begin{aligned}
g_0&=2M(2(M-1)+1)+M(p+6)+p(p-1)+2p+(p-1)+20,\\
g_1&=\ell(MQ^2)(g_0+2)+5,\qquad g_2=g_1+M(g_1+1)+4,\\
g_3&=M+4+M(g_2+9)+M(g_2+2)+4\\
&\le\mathrm{gain}:=100(M+1)^4(\ell(MQ^2)+1).
\end{aligned}
$$

The trial computes $Y$ twice and both powered sides even when $Y=0$ or the sign test fails. The search charges a shift and addition per trial and includes the integer logarithm for its depth. Each $C_i$ recomputes the ticks in its sum. The score recomputes the gain numerators after the new weights are formed using the old vector. These counts follow by adding the operations in (7)–(8).

**Theorem 2 (charged path).** Define the slot and preparation reserves

$$
\begin{aligned}
\mathrm{slots}&=M^2(3U+(n+2)V+1)+4(nd+1)+n+1,\\
\mathrm{setup}&=\mathrm{slots}+2M^2nVU+4(nd+1)+n+s+M+2 .
\end{aligned}
$$

With operand width $P$ from §6 put

$$
\begin{aligned}
\mathrm{units}&=\mathrm{setup}+\mathrm{calls}
 +N(\mathrm{draw}+\mathrm{decode}+\mathrm{gain}+1)+HBR+P,\\
\mathrm{work}&=\mathrm{units}\,P^2 .
\end{aligned}
$$

For every tape under Theorem 1 the charged program preserves the abort flag or returns the prescribed pair (9). Its call count satisfies (10). Its unit count $\mathcal U$ satisfies $\mathcal U\le2\,\mathrm{units}$ and $\mathcal U P^2\le2\,\mathrm{work}$. Both returned integers are strictly below $2^P$ on every completion.

**Proof.** At each visited iteration charge the measured draw and one dispatch. An abort retains all charges through the failed row. Only a completed draw incurs decoding and update. The measured choices agree with prefix inversion, the decoder with the code bijection, and the register step with (8). Inducting on the remaining stages preserves the optional result and interior call count, with loop charge $u_*\le N(\mathrm{draw}+\mathrm{decode}+\mathrm{gain}+1)$. The program charges the whole tape, including unused bits, and eight multiplications and one truncated subtraction for (9) on completion. In total,

$$
\mathcal U=w_0+2v_0+m_0+a_0+M+z_0+(c_0+j_*)+HBR+u_*+
9\mathbf1_{\rm completed}.
$$

The closed forward counts use a single shared assembly. By the preparation bounds, $w_0+M\le\mathrm{slots}$, $\mathrm{slots}+z_0\le\mathrm{setup}$ and $2v_0+m_0+a_0\le\mathrm{setup}$. Since $P\ge9$, addition gives the two charge bounds. The final widths follow below.

## 6. Integer widths and storage

Let $\Lambda=2M^2Q^4$, $L=\ell(\Lambda)$. The scheduled widths are

$$
\begin{aligned}
P_{\rm trial}&=1+4(M+2)^2\big(L(N+1)+B\big),\\
P_{\rm acc}&=1+L\big(N(N+1)+N+1\big),\\
P&=P_{\rm trial}+P_{\rm acc}+B+h+s+L\\
 &\quad+\ell(J)+\ell(N)+\ell(R)+\ell(\mathrm{slots})+16 .
\end{aligned}
$$

After $t$ completed updates, including any prefix before an abort,

$$
0<d_0\le M\Lambda^t,\qquad
0<u_1\le\Lambda^{t(t+1)/2},\qquad
u_0\le tMQ u_1 .
$$

Indeed $C_i\le M^2Q^3$, so a step multiplies each weight by at most $\Lambda$, increases the accumulated value by at most $MQ$ and multiplies its denominator by $D_0\le\Lambda^{t+1}$. The bounds follow by induction from the initial register. In particular $u_0,u_1,tu_1$ are strictly below $2^{1+L(t(t+1)/2+t+1)}$. The partial products in the numerator update obey the next register bound by nonnegativity.

For (7) put $Z=\max\{LN,nd\,\ell(J+1)+n\ell(M)\}$ and $V_0=2^Z$. Before any of the $N$ updates, $d_0$ and every $b_i'$ are at most $V_0$. All visited ticks, including failed trials, are below $2^{\ell(MQ^2)}\le V_0^4$. The mass sum is at most $V_0^3$, $A_i\le V_0^3$, $B_k\le V_0^7$, $X_i\le V_0^4$ and $S_X\le V_0^{4p+1}$. Thus the powers, partial products and both sides in (7) are bounded by $V_0^{4p^2}<2^{P_{\rm trial}}$. Bounding the factors separately handles zero final products. Finally $T_0,2W\le2^B$, $Q\le2^L$, and $u_0,Nu_1<2^{P_{\rm acc}}$ at completion. Both operands in the subtraction and the numerator and positive denominator in (9) are strictly below $2^P$.

### Indexed arithmetic model

The storage schedule, in bits, is

$$
\mathrm{store}=
\big(\mathrm{slots}+n(h+2)+M+U+V+N+1\big)P+HBR .
$$

Here $\mathrm{slots}$ allows two endpoint arrays and their differences, the $n+1$ forward rows, a terminal row and a total per pair position, plus space for the shared powers and factors. The remaining terms reserve space for word processing, vectors, short rows, loop state and the padded tape. This is a separate budget function. The theorem proves its polynomial bound and the component width and table bounds. It contains no trace of peak allocation.

The interpretation assumes indexed access to shared arrays, row indices computed arithmetically, a cached block length, a tape cursor, one current word, reusable scratch space, current and next weight vectors and one unreduced accumulator. It requires only the visited branch. Trace lists can be counted as the run proceeds. No exhaustive prefix table, tape enumeration or continuation tree is required. The schedule treats a short-row summand as a bounded number of indexed reads, guards and integer operations. Indexing, writes outside the charged cache, endpoint corrections, scalar parameter setup, binary lengths, bit conversion and loop control require implementation support beyond the explicit counters. The $P^2$ weight models elementary arithmetic such as schoolbook multiplication and division. It does not certify the runtime of compiled Lean or a bit-machine simulation. For the distinction between a counter and a program preserving sharing see [Nipkow, §4, pp. 3–5](https://www.proof.cit.tum.de/~nipkow/pubs/aplas17.pdf#page=3). [Cook and Reckhow, §4, Theorem 2(a)](https://www.cs.utoronto.ca/~sacook/homepage/rams.pdf#page=8) treat simulation under specific RAM cost conventions.

**External work.** Each request uses the pair, grid, precision and a prefix index bounded by $C\le2^h$. Its answer needs at most $s+1$ bits. Computing the event in (4) can require comparing each of $M$ densities with the $d+1$ thresholds, followed by a code comparison. The oracle must handle ties and evaluate the probability. Add its preparation, communication, individual call costs and memory separately. The same applies to establishing (1). The theorem gives no construction of this interface from samples alone or from a list of pairwise overlaps.

## 7. The two growth laws

**Theorem 3 (polynomial schedules).** For any nonnegative integer input $a=(n,M,b,K,Q)$, write

$$
\mathcal T(a)=s+d+J+B+N+R+\mathrm{calls}+HBR+
\mathrm{slots}+P+\mathrm{units}+\mathrm{work}+\mathrm{store}.
$$

Here only the resource formulas extend to arbitrary natural inputs. Subtraction in these counters truncates at zero. In particular, use $M\max(M-1,0)$ for $q$ and $\max(M-2,0)$ in the call budget (10). At $Q=0$ no active estimator or $1/Q$ accuracy statement is involved. Set

$$
\begin{aligned}
K'&=2Kn(n+1)M(M+1), & Q'&=440M^3+Q, & b'&=\ell(4M)+n^2+b,\\
a_s&=(n,M,b,K',Q'), & a_p&=(n,M,b',K',Q').
\end{aligned}
$$

The transformed inputs use the original $K$ as the simultaneous confidence parameter and the original $Q$ as extra resolution. In $a_p$ the original $b$ is a pilot tolerance parameter. Define

$$
\mathcal B(a)=\mathcal T(a)+\mathcal T(a_s)+\mathcal T(a_p)+M^2(b'+2).
$$

There exists one integer $k$ such that $\mathcal B(a)\le(n+M+b+K+Q+2)^k$ for every $a$. The proof uses closure under sums, products, fixed powers and substitution, with $\ell(t)\le t+1$. Large integers such as $C,D,W$ enter through widths. The reserve $+P$ in $\mathrm{units}$ is included before multiplication by $P^2$. The sum $\mathcal B$ bounds alternative schedules together. A single evaluation uses its chosen schedule.

Fix one array of experiments before varying the growth law or $\gamma>0$. Use $E=\lceil\exp(n\gamma)\rceil$ and $F=\lceil n\gamma\rceil$ with $n\ge1$ and $F\ge2$ on the linear path. The exact substitutions below use subscripts $m=E,F$ for the formulas of §§2–6 evaluated at $(n,m,b_m,K_m,Q_m)$, with any active parameters. In the last row $b,K,Q$ are the original inputs of Theorem 3.

| Quantity | Exponential | Linear |
| --- | --- | --- |
| Grid depth $d_m$ | $nQ_E(\ell(Q_E)+(n+2)\ell(E)+nb_E)$ | $nQ_F(\ell(Q_F)+(n+2)\ell(F)+nb_F)$ |
| Fractional bits $s_m$ | $\ell(6n)+E\ell(d_E+2)+u_E$ | $\ell(6n)+F\ell(d_F+2)+u_F$ |
| Stages $N_m$ | $E^2Q_E^3+2K_EQ_E^2$ | $F^2Q_F^3+2K_FQ_F^2$ |
| Prefix call bound | $2E(E-1)U_E+N_E n(E-2)\ell(d_E+2)$ | $2F(F-1)U_F+N_F n(F-2)\ell(d_F+2)$ |
| Tape bits | $H_E B_E R_E$ | $H_F B_F R_F$ |
| Weighted charge bound | $2\,\mathrm{units}_E P_E^2$ | $2\,\mathrm{units}_F P_F^2$ |
| Storage schedule | $(\mathrm{slots}_E+n(h_E+2)+E+U_E+V_E+N_E+1)P_E+H_E B_E R_E$ | $(\mathrm{slots}_F+n(h_F+2)+F+U_F+V_F+N_F+1)P_F+H_F B_F R_F$ |
| Bound on $\mathcal B$ | $(n+E+b+K+Q+2)^k$ | $(n+F+b+K+Q+2)^k$ |

Polynomial dependence here is on the **numerical** $K,Q$ and on the scale exponent $b$. With $Q_m=440m^3$ the first term of $N_m$ alone is $440^3m^{11}$. For polynomially bounded auxiliary inputs in $n$, the first path has an exponential upper envelope in $n$ and the second a polynomial one for fixed $\gamma$. The floor in (1) can require an arbitrarily large $b$. The growth substitution supplies no uniform cost of finding that floor or computing the ceilings from arbitrary real names.

The [analytical formula](fourier.md#the-experiment-and-the-transform) has one parameterized single-observation integral, two Euclidean integrations of dimension $M$, sums over $M$ labels, $M$ weight coordinates with $M$ nonnegativity constraints and one normalization, and two scalar parameters. Its sample size enters through a power. On the two paths these dimensions use $E$ and $F$ respectively. The numerical schedule expands with $n$ even for fixed $M$. It uses (4) and optimizes over the $M$ weights through (8). It does not evaluate the risk, the product mixture or a sum over words.

Equation (3) gives the finite comparisons on accurate tapes. The [simultaneous argument](tapes.md#6-consequences-for-the-four-tests) requires joint control of the cells for conclusions about both exponents and the rate sets. The single-cell theorem by itself gives no such event. The [screening result](../attempts/W15_screenpaper_01.md) treats the choice between a promised floor and an unrestricted pilot. A quiet decision without a promise can forfeit the finite lower comparison. Neither branch gives a bounded-precision decision at every exact sample threshold.

## Formal record

The main verification target is [MinimaxTesting.classification](../../Statement/Classification.lean#L28) at revision `c81c698eaee5d2941acabf8dfbf2e80e3dec0e4b0e632a7cc30af03a31f07127`. It includes [resolution, Components and PathClaims](../../Statement/Resolution.lean#L15-L26) and [execution](../../Statement/Execution.lean#L164). The [log](../logs/classification-c81c698.log) records the allowed axioms, acceptance by Lean and Lean4Lean, 55,477 declarations and exit 0. Run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification` from the repository root in the [pinned environment](../ENVIRONMENT.md).

The following declarations have prefix `MinimaxTesting`. The first group uses this same revision. Links identify the exported propositions and their component proofs.

| Result | Source |
| --- | --- |
| Theorem 1, access | [Pilot.Replies](../../Statement/PilotProgram.lean#L28), [Joint.Access and access](../../Statement/JointAccess.lean#L15), [Prefix.close](../../Statement/PrefixLaw.lean#L29) |
| Theorem 1, direct error and tape law, T27 | [Cap.AccuracyClaims](../../Statement/Execution.lean#L66), [Experiment.direct and direct_score](../../Statement/DirectScore.lean#L14), [Prefix.precise_risk and precise_sampler](../../Statement/DirectRisk.lean#L12), [Cap.accurate_tree](../../Statement/DirectBudget.lean), [Prefix.grid_bits and answer_bits](../../Statement/SamplingBits.lean) |
| §2, interval queries, T28 | [Interval.PairClaims](../../Statement/Execution.lean#L107), [Interval.draw_spec](../../Statement/Interval.lean#L115), [Interval.PairLaw and pair_law](../../Statement/IntervalPair.lean#L48) |
| §§2 and 5, preprocessing, T29 and T32 | [Table.schedule_cost](../../Statement/TableSchedule.lean#L51), [Table.forward](../../Statement/TableForward.lean#L26), [Table.costs and guarantees](../../Statement/TableResult.lean#L19), [Table.extra](../../Statement/TableCost.lean#L77), [Table.poolSpec](../../Statement/TablePool.lean), [Table.Assembly and assembly](../../Statement/TableAssembly.lean#L53), [Counts.bits](../../Statement/CountsBits.lean) |
| §§2–4, actual law and payout, T33 | [Work.ProgramClaims](../../Statement/Execution.lean#L119), [Work.program_runs](../../Statement/WorkProgram.lean#L29), [Work.represents_step](../../Statement/WorkState.lean#L48), [Work.payout_value](../../Statement/WorkPay.lean), [Work.deliver](../../Statement/WorkDeliver.lean#L18) |
| §§3, 5 and 6, register, T34 | [MW.GainInt.ticks_eq](../../Statement/GainInteger.lean#L137), [MW.GainInt.transition](../../Statement/GainTransition.lean), [Work.Register.Count.step_spec](../../Statement/RegisterCost.lean#L147), [Safe](../../Statement/RegisterBounds.lean), [TrialSpace](../../Statement/RegisterTrials.lean), [AdvanceSpace](../../Statement/RegisterSpace.lean), [Work.Register.guarantees](../../Statement/Registers.lean#L66) |
| §§2, 3 and 5, code order and cost, T35 | [Work.Radix.position and digit_formula](../../Statement/Radix.lean#L18), [Work.Radix.evaluate_spec, Space and guarantees](../../Statement/RadixCost.lean#L82) |
| Theorems 2–3, widths and schedules, T36 | [Resource.Poly](../../Statement/ResourcePoly.lean#L9), [Resource.Input and substitutions](../../Statement/ResourceShape.lean#L14), [schedule functions](../../Statement/ResourceSchedule.lean#L13-L46), [Resource.Input.Measured and measured](../../Statement/ResourceBounds.lean), [Resource.Input.Payment and payment](../../Statement/ResourcePay.lean#L53) |
| §5, short rows and aborts, T37 | [Work.Short.scan_spec](../../Statement/ShortScan.lean), [accounting](../../Statement/ShortCount.lean), [draw_spec](../../Statement/ShortDraw.lean#L65), [Work.Short.guarantees](../../Statement/Short.lean#L29) |
| Theorems 1–2, same charged execution, T39 | [Work.Path.run_spec](../../Statement/PathCounter.lean#L39), [execute and billed](../../Statement/PathCharge.lean#L43), [Constraint, Accurate, Success, Delivered and delivered](../../Statement/PathDelivery.lean#L19) |

The earlier results used in §§1–4 and 7 have separate verification records.

| Result | Declaration, revision and evidence |
| --- | --- |
| Full mixture guarantee | [mixtureProof](../../Statement/Formal.lean), [`a0bfb55`](../logs/f1-a0bfb55.log), [Mixture converse](mixture.md) |
| Analytical comparison and approval | [FourierTests.synthesis](../../Statement/Synthesis.lean), [`01d1a31`](../logs/synthesis-01d1a31.log), [Fourier bounds](fourier.md) |
| Normalization, online estimate, grid | [streaming](../../Statement/Streaming.lean), [`e6d5475`](../logs/streaming-e6d5475.log), [Optimizer](optimizer.md) |
| Proposal, finite tapes and (3) | [computation](../../Statement/Computation.lean), [`4639118`](../logs/computation-4639118.log), [AllCells.bounds](../../Statement/AllCellsTests.lean#L39), [Sampling](sampling.md), [Tapes](tapes.md) |

The [attempt record](../attempts/W14_executionpaper_01.md) links the independent reviews and replication details. These results use no numerical experiments.
