# Screening small overlaps in minimax identification

## Abstract

How much precision does a numerical bound need when the true error could be zero? We use one-observation overlaps to decide when to run a randomized estimator and when to return zero. With a promised lower bound on the largest positive overlap, the procedure retains the finite square-root guarantee for minimax error. Without a promise, the pilot may return zero at positive risk. Such a return certifies that the risk is strictly below $2^{-n^2}$. This suffices to preserve both error and success exponents. We prove these conclusions for the fractions returned by the integer program, counting rejection as failure. For a fixed array of experiments one confidence event covers every sample size and label count. Almost surely, both exponents and every limiting error agree with the minimax values simultaneously at all positive exponential and linear growth rates.

## 1. The question in one cell

Call a pair $(n,M)$ with $n\ge1$ and $M\ge2$ a cell. Under the unknown label $i$ the sample law is $R_i^{\otimes n}$ on the product of $n$ copies of an arbitrary measurable space. Labels may have identical laws or mutually singular laws. Write

$$
r=e_n^\star=\inf_K\max_i\sum_{j\ne i}\mathbb E_{R_i^{\otimes n}} K(j\mid X^n),
\qquad S=1-r.
$$

The [decision rule](../../Statement.lean#L28-L75) is a single measurable probability vector at each sample. Uniform guessing gives $S\ge1/M$. We use the reference law $\mu=M^{-1}\sum_i R_i$ for integration. There is no prior on the true label. The probability statements below concern randomness in **computing a bound** for these laws.

Let $B_{\rm mix}$ be the [full mixture converse](../../Statement.lean#L87-L118). Every weight vector in the closed simplex is allowed for the common mixture of product laws. Each label optimizes its own order above one and direction. Infinite forward and reverse divergences give contributions zero and $-\infty$, respectively, before taking the maximum. The [mixture theorem](mixture.md) gives $1-\sqrt S\le B_{\rm mix}\le r$.

Our numerical target $T$ is the [one-observation Fourier bound](fourier.md) at order $M+2$ for **this experiment** and $\mu$. With $f_i=dR_i/d\mu$ and $x_i=\prod_{j=1}^n f_i(X_j)$, the following identity links it to the sample likelihoods.

$$
T=\sup_{w\in\Delta_M}\mathbb E_{\mu^{\otimes n}}
\left[w\cdot x-\|(w_i x_i)_i\|_{M+2}\right].
$$

The program uses one-observation integrals only. In particular it never requests the product expectation in this identity. The extra term in the middle inequality below leaves room for a downward numerical error.

$$
\left(1-\frac1{M+2}\right)r\le T\le r,\qquad
1-\sqrt S+\frac{r\sqrt S}{4}\le T,\qquad
1-T\le 2S. \tag{1}
$$

## 2. The pilot

Set $a_{ij}=\int\min(f_i,f_j)\,d\mu$ for $i\ne j$. Fix an integer precision $b\ge0$ and let $\delta=2^{-b}$. Obtain readings $p_{ij}$ with $|p_{ij}-a_{ij}|\le\delta$ on all distinct ordered pairs. Call the cell **quiet** if every reading is at most $2\delta$, including ties. A quiet cell returns the integer pair $(0,1)$ immediately. An **active** cell runs the program of §3.

Write $\ell(m)=1+\lfloor\log_2 m\rfloor$ for a positive integer $m$. The two choices of $b$ answer different finite questions.

| Mode | Input | Precision $b$ | What a quiet result certifies |
| --- | --- | --- | --- |
| With a promise | Integer $b_0\ge0$ such that $\max_{i\ne j}a_{ij}$ is zero or at least $2^{-b_0}$ | $b_0+2$ | $r=T=B_{\rm mix}=0$ |
| Without a promise | Any integer $s_0\ge0$ | $\ell(4M)+n^2+s_0$ | $r<2^{-n^2-s_0}$ |

**Theorem 1 (pilot decisions).** Both rows hold for every admissible set of readings. In the first row the pilot is quiet exactly when all distinct-pair overlaps vanish. In either mode an active cell has a distinct pair with overlap at least $2^{-b}$. In the second row, for any $0<\varepsilon<1$ with $2^{-s_0}\le\min(\varepsilon,1-\varepsilon)$, a quiet result certifies $r\le\varepsilon$ and rules out $r\ge1-\varepsilon$.

**Proof.** The [overlap inequalities](certificates.md) give

$$
\frac{a_{ij}^n}{2}\le r\le (M-1)\max_{k\ne l}a_{kl}.
$$

For the lower bound, the sum of the two error probabilities dominates the integral of the smaller sample density. This density dominates the product of the smaller one-observation densities. For the upper bound, select a largest density on the first observation alone. Under label $i$, the contribution of choosing $j\ne i$ is bounded by $a_{ij}$.

A reading above $2\delta$ implies an overlap above $\delta$. Under the promise any positive maximum is at least $4\delta$ and gives a reading at least $3\delta$. Zero overlaps give readings at most $\delta$. The two inequalities and (1) settle the zero case. Without the promise, quiet readings imply

$$
r\le 3(M-1)\delta <4M\delta\le 2^{-n^2-s_0}.
$$

This strict bound gives both tolerance decisions. Choosing $s_0=0$ suffices for all the asymptotic conclusions.

**Why the exception matters.** On the [blank and private symbol family](precision.md#the-family), each label gives the same blank with probability $t$ and its own symbol otherwise. The formula for a single-observation query gives $a_{ij}=t$ by taking the minimum of the two densities. At $t=3\delta$ in the second row, readings of $2\delta$ are allowed. The pilot returns zero although $r=(1-1/M)t^n>0$. Thus an upper certificate on quiet cells cannot supply the finite lower comparison in (1) or even $1-\sqrt S\le y$ for the returned value $y$. The analytical statement (1) about $T$ still holds.

The [additive precision obstruction](precision.md#theorem-1-finite-dependence-precludes-uniform-certification) treats a broader question in its own access model. For real replies within any requested positive tolerances, it excludes uniform positivity decisions with confidence above one half on this family, assuming almost sure finite dependence at a strictly interior zero-input table, a seed law independent of the input, measurable positive-output events and correctness for every admissible table. A requirement to provide the exact floor of each scaled integral would specify a different oracle.

## 3. What an active run returns

Fix integers $L\ge1$ and $Q\ge440M^3$, including on quiet cells. Use

$$
K=2Ln(n+1)M(M+1),\qquad \eta=1/Q,\qquad N=M^2Q^3+2KQ^2.
$$

Here $K$ sets a failure allowance and $Q$ controls precision. We describe the inputs and output of the [integer estimator](execution.md). A quiet cell needs none of the additional queries or random bits below.

### One-observation access

Put

$$
\begin{aligned}
J&=nQ,& \beta&=J/(J+1),& u&=\ell(Q)+(n+2)\ell(M)+bn,\\
d&=Ju,& C&=(d+2)^M,& s&=\ell(6n)+M\ell(d+2)+u.
\end{aligned}
$$

Encode $f_i(X)$ by digit $k+1$ for the first $0\le k\le d$ with $f_i(X)\ge M\beta^k$, or by zero if no such $k$ exists. For each distinct ordered pair $(i,j)$, form a base-$(d+2)$ integer $g_{ij}(X)$ with the digit for $i$ most significant and that for $j$ next. Place the remaining digits in increasing label order from least significant upwards. Under $\mu$ ask for probabilities of the events $g_{ij}(X)<k$. These queries can involve **all** $M$ densities at a single observation.

For every $0\le k\le C$ the cumulative reply $z_{ij}(k)$ must be within $2^{-s}$ of this probability, with endpoints exactly zero and one. Off the diagonal require $z_{ij}(k)=A_{ij,k}/2^s$ with integers $0\le A_{ij,k}\le2^s$. The formal premise includes closeness and exact endpoints on the diagonal, using the ordinary radix positions there. The true cumulative distribution supplies this extension. Execution skips diagonal entries.

Fix the pilot readings and all reply functions before sampling. The program can choose the next index from previous answers and bits. The **same function** must answer that index across tapes. Replies need no monotonicity. Replacing each numerator by $A_{ij,k}+2k$ gives nondecreasing integers with total $D=2^s+2C$, since adjacent errors can decrease the uncorrected increment by at most two units.

Such inputs exist for every experiment. For the pilot and the cumulative probabilities, taking the floor at the requested binary precision is one possible witness. With an approximation to half a mesh unit, clipping to $[0,1]$ and rounding to nearest also suffices, setting known endpoints exactly. These statements give no general algorithm for integrating arbitrary measurable functions.

### The finite law

The [pair sampler](sampling.md) uses the corrected masses to draw an ordered pair, a terminal pair of exponent sums, then an increment and a joint code for each of $n$ positions in reverse order. For each pair it weights words by the smaller of the two products of decoded densities. A positive digit $k+1$ decodes to $M\beta^k$, and zero decodes to zero. The [optimizer](optimizer.md) updates $M$ weights from the full decoded word. Reserve $HBR$ independent fair bits per active run, with

$$
H=(2n+2)N,\qquad R=\ell(KH),\qquad
B=1+n(s+2+M\ell(d+2))+nd\ell(J+1)+(n+2)\ell(M).
$$

There are $H$ potential sampling calls, each with $R$ trials of at most $B$ bits. Count every padded tape, including unused suffixes, with mass $2^{-HBR}$.

Write $W=D^n(J+1)^{nd}$ and let $P_0$ be the pooled integer mass. The proposal mass is $A'=P_0/(2W)$. If the program completes with accumulated gain $a/c$ it returns

$$
\left(P_0(Qa-44Nc)_+,\ 2WNQc\right),\qquad
y=A'\max\{0,a/(Nc)-44/Q\}. \tag{2}
$$

A failed draw terminates the run with a separate rejection outcome $\bot$. Define $y(\bot)=0$ to obtain a numerical array everywhere. The probability guarantee below requires completion.

**Theorem 2 (one active cell).** For either pilot mode and every fixed input satisfying the stated conditions, there exists a set of tapes of probability at least $1-2/K$ on which the answer is a pair with positive denominator. Its ratio $y$ satisfies

$$
0\le T-y\le
\min\left\{\frac{110M^2r}{Q},\frac{220M^2T}{Q},\frac{r}{4M}\right\}. \tag{3}
$$

In particular $Q\ge\max\{440M^3,\lceil220M^2/\xi\rceil\}$ gives $T-y\le \xi T$ there for $\xi>0$. A returned pair confirms completion. It carries no flag certifying accuracy.

**Proof.** Let $A$ be the sum over unordered pairs of the integrals of the smaller sample density. This is a proof quantity. The pilot supplies $A\ge2^{-bn}$, and the overlap comparison gives $A\le M(M-1)r$. The [sampling estimates](sampling.md) at the precision above give $A/2\le A'\le2A$. For a decoded product vector $v$ let $\rho(v)=\sum_{i<j}\min(v_i,v_j)$. The normalized objective $F(w)$ is the mean under the corrected proposal of

$$
\frac{w\cdot v-\|(w_i v_i)_i\|_{M+2}}{\rho(v)}
$$

with value zero when $\rho(v)=0$. Uniformly in $w$, the difference between $A'F(w)$ and the corresponding expectation in §1 is at most $10\eta A$. Consequently $|A'\sup_w F(w)-T|\le10\eta A$.

For ideal draws the [online estimate](optimizer.md) places the average gain $z=a/(Nc)$ between $\sup_w F(w)-6\eta$ and $\sup_w F(w)+2\eta$ except with probability at most $2Q^2/N$. On this event $|A'z-T|\le22\eta A$. Subtracting $44\eta A'$ covers this error, and truncation at zero preserves $y\le T$. The downward difference is at most $22\eta A+44\eta A'\le110\eta A$. Use $A\le M^2r$, $r\le2T$ and $Q\ge440M^3$ to obtain (3).

For a reached positive row of total $m$ take $V'=2^{\lceil\log_2 m\rceil}$. Draw a uniform integer below $V'$ and accept it if below $m$, then search for the first cumulative count strictly above it. Compare [Saad et al., Algorithm 3](https://arxiv.org/pdf/2003.03830#page=5). With a cap of $R$ trials an entry of weight $w$ receives unconditional probability

$$
\frac wm\left[1-(1-m/V')^R\right].
$$

The lost mass per call is at most $2^{-R}$. By the [finite tape argument](tapes.md), composing these factors along adaptive paths costs at most $H2^{-R}$ in probability. Conditioning on survival could change the relative weights of different paths. The concrete program has the capped recursion's terminal law and issues (2) on completion. The sum of the two allowances covers rejection and inaccurate completion together.

$$
\frac{2Q^2}{N}+H2^{-R}\le\frac1K+\frac1K.
$$

The integer register bound ensures a positive denominator on every completion. In this argument the direct comparison with the given $T$ uses the same gain event as the risk comparison.

## 4. A joint event for actual answers

Fix **one array** of experiments, pilot modes, precisions, and admissible reply functions. Each may vary with $(n,M)$, including the observation space. Keep $L$ common. No relation between experiments in neighboring cells is needed. All growth laws and rates below use this array, so two paths through a cell see the same experiment and the same answer.

A cell's answer is **sound** in this application if it is a returned pair with positive denominator and satisfies the applicable comparisons. Active cells and all cells in promised mode must satisfy (3) and the finite comparisons of §5. Only a quiet cell in the mode without a promise can use the alternative $y=0$ with $r\le2^{-n^2}$. Theorem 1 gives the stronger strict bound on this branch.

**Theorem 3 (simultaneous completion and accuracy).** The finite answer laws admit a common probability space with measurable numerical coordinates. There exists a measurable event $G$ with

$$
\Pr(G)\ge1-\frac1{2L}
$$

on which **every** admissible cell is sound. Furthermore, with probability one there exists a row index $n_0$ such that every $n\ge n_0$ and **every** $M\ge2$ give sound answers. Neither statement requires independence across cells.

**Proof.** For an active cell reindex the entire collection of padded tapes by a finite set of consecutive integers. Apply the execution function to each index, retaining rejection as $\bot$. If many tapes give one answer, the answer receives all their mass. The law is uniform on **indices**. A quiet cell has one index with answer $(0,1)$.

For each cell there exists an exceptional set $D_{nM}$ of indices of mass at most $2/K$. For an active cell transport the complement of Theorem 2's witness set under the reindexing. Every index outside $D_{nM}$ has (3), which implies the finite comparisons as shown below. For quiet cells take $D_{nM}=\varnothing$ and apply Theorem 1.

Assign arbitrary singleton laws at inadmissible indices. For any fixed array of these finite laws, subdivide $[0,1)$ in each cell into consecutive half-open intervals of equal length, one for each index. The same uniform real selects a measurable index in each cell with the prescribed marginal. These maps can be chosen from the laws alone, before specifying any accuracy predicates. Only the finite sets of indices need this realization. The underlying observation spaces remain arbitrary. See [Vákár and Ong, §10, Lemmas 5–6](https://arxiv.org/pdf/1810.01837v2#page=29) for general randomization results allowing a failure outcome.

Let $F_{nM}$ be failure of soundness. It is **contained in** the preimage of $D_{nM}$. The reverse inclusion is unnecessary. For integers $d_0\ge1$ and $e_0\ge2$, countable subadditivity gives

$$
\Pr\left(\bigcup_{n\ge d_0,\ M\ge e_0}F_{nM}\right)
\le\frac1L\sum_{n\ge d_0}\frac1{n(n+1)}
             \sum_{M\ge e_0}\frac1{M(M+1)}
=\frac1{Ld_0 e_0}. \tag{4}
$$

Take $(d_0,e_0)=(1,2)$ and exclude the union to obtain $G$. Letting $d_0$ grow with $e_0=2$ proves the almost sure assertion. This argument also applies to a supplied coupling with the same marginal bounds. For a related use of summable allowances and a restriction to a tail, see [Howard et al., Appendix A.1, equation (46)](https://arxiv.org/pdf/1810.08240v10#page=26).

The event may depend on the fixed inputs. The theorem asserts neither a particular choice of all the exceptional sets nor a simultaneous event over all possible oracle tables. The coupling gives existence of a probability space. The program executes one cell at a time.

### Why keep the rejection outcome?

The weaker numerical condition called `Screened` in the proof allows a report $y$ if some approved score $x$ exists and either $y=x$ or $y=0$ with $r\le2^{-n^2}$. Approval requires a Fourier witness $t$ with the given $n,M,r,B_{\rm mix}$ and $0\le t-x\le r/(4M)$. In that definition the witness can come from another experiment with matching scalar values. In (3) it is the specific $T$ from §1.

A rejected active tape read as zero would satisfy the weaker numerical condition whenever the true risk is tiny, by taking $x=T$. A quiet return of zero is a genuine completion. Theorem 3 distinguishes the two by keeping the answer until after imposing soundness. It also implies the weaker numerical condition, taking $x=y$ on the full comparison and $x=T$ for the quiet exception. This last choice is only a proof witness.

## 5. Finite sample decisions

**Theorem 4 (finite comparisons).** On $G$, for every active cell and every cell with a promise, put $c_M=1-1/(M+2)-1/(4M)$. Then

$$
\begin{aligned}
1-\sqrt S&\le y\le r,&
1-\sqrt{1-B_{\rm mix}}&\le y\le1-(1-B_{\rm mix})^2,\\
c_Mr&\le y,& S&\le1-y\le\tfrac94 S.
\end{aligned} \tag{5}
$$

In particular $y\in[0,1]$. For $0<\varepsilon<1$ the following tests apply in these cells.

| Target | Sufficient | Necessary |
| --- | --- | --- |
| $r\le\varepsilon$ | $y\le c_M\varepsilon$ | $y\le\varepsilon$ |
| $r\ge1-\varepsilon$ | $y\ge1-\varepsilon$ | $y\ge\max\{c_M(1-\varepsilon),1-9\varepsilon/4\}$ |

**Proof.** Since $1/M\le S\le\sqrt S$, the loss $r/(4M)$ in (3) is at most both $r\sqrt S/4$ and $S/4$. Apply (1) to get the square-root and success bounds, then subtract $r/(4M)$ from the linear comparison in (1). The two inequalities for $B_{\rm mix}$ in §1 give $B_{\rm mix}\le r\le1-(1-B_{\rm mix})^2$. Monotonicity of $1-\sqrt{1-r}$ gives the remaining comparison. The table follows from $0<c_M$, $c_Mr\le y\le r$ and $1-y\le9S/4$.

The threshold gaps are $(1-c_M)\varepsilon$ and $\min\{(1-c_M)(1-\varepsilon),5\varepsilon/4\}$. The square-root bracket on either $v=y$ or $v=B_{\rm mix}$ also gives a sufficient reliability test $v\le1-\sqrt{1-\varepsilon}$ and a necessary high-error test $v\ge1-\sqrt\varepsilon$. The bracket on $B_{\rm mix}$ holds deterministically in all cells.

**Sets of sample sizes.** For any path $M=m(n)$ restrict to $n\ge1$ with $m(n)\ge2$. If no admissible cell on the path allows the quiet exception, the sufficient set is contained in the true set, which is contained in the necessary set, for each row of the table. This holds simultaneously on $G$ for every such path and every tolerance. The same inclusions hold upon replacing each set $A$ by

$$
\{n\text{ admissible}\mid j\in A\text{ for every admissible }j\ge n\}.
$$

For nonempty sets the first minimum gives the first qualifying size. The minimum after this replacement gives the first permanent guarantee. An empty necessary set excludes the target. An empty sufficient set can leave it open. No monotonicity in $n$ is assumed.

A quiet cell without a promise uses the separate test in Theorem 1 at the chosen resolution. Even when its actual risk happens to vanish, the quiet exception is allowed by this mode. The no-exception premise of the path statement concerns the designated branch.

**Exact membership.** The numerical thresholds leave gaps. The separate [all-orders criterion](rate-sets.md) resolves equality analytically. Let $T_k$ denote the same Fourier construction at power $k+2$ and put $\alpha_k=1-1/(k+2)$. We have $\alpha_k r\le T_k\le r$ and hence $T_k\to r$. It follows that

$$
r\le\varepsilon\iff\forall k\ge0,\ T_k\le\varepsilon,\qquad
r\ge1-\varepsilon\iff\forall k\ge0,\ T_k\ge\alpha_k(1-\varepsilon).
$$

These are tests over all integer $k$, with no finite stopping guarantee at equality.

## 6. All rates on both grids

For each $\gamma>0$ consider the two paths

$$
m_E(n,\gamma)=\lceil\exp(n\gamma)\rceil,\qquad
m_D(n,\gamma)=\lceil n\gamma\rceil .
$$

Keep only admissible indices. For a sequence $v$ eventually in $[0,1]$, write

$$
\mathcal E(v)=
\left(\liminf_{n\to\infty}\frac{-\log v_n}{n},
      \limsup_{n\to\infty}\frac{-\log v_n}{n}\right),
\qquad -\log 0=+\infty .
$$

**Theorem 5 (limits with or without a promise).** On $G$, and also almost surely, the following statements hold simultaneously for both paths and every $\gamma>0$. Each array is evaluated along the indicated path.

$$
\begin{aligned}
\mathcal E(y)&=\mathcal E(r)=\mathcal E(B_{\rm mix}),\\
\mathcal E(1-y)&=\mathcal E(1-r),\\
r_n\to a&\iff y_n\to a &&(a\in\mathbb R),\\
r_n\to a&\iff B_{{\rm mix},n}\to a &&(a=0,1).
\end{aligned}
$$

Consequently the reliable rates and the rates of convergence to error one agree separately for all three quantities, including membership at every boundary. Any thresholds defined by these sets agree across the three quantities within each regime. The sets can be empty, and no interval hypothesis is needed. The numerical answer also preserves intermediate limits and failure of convergence. The [rate set classification](rate-sets.md) describes the possibilities for the two grids together.

**Proof.** Start with an outcome for which every sufficiently large row is sound at every $M\ge2$. Theorem 3 supplies such outcomes almost surely, and every outcome in $G$ qualifies. Now choose either path and any positive rate. Both paths tend to infinity. This order of quantifiers avoids taking a union of null sets indexed by real rates.

In a cell with (5), $r/2\le y\le r$. Zeros agree exactly, and on positive terms the two error exponents differ by at most $\log(2)/n$. The same comparison always holds for $B_{\rm mix}$. In a quiet exception, $y=0$ and $r\le2^{-n^2}$. Here the error exponents are both at least $n\log 2$, with the reported exponent infinite. For every fixed finite cutoff, the exponents capped there therefore agree eventually on all exceptional cells. On the other cells their capped differences tend to zero. This proves both extended limit equalities for error, since any unequal pair of lower or upper limits would be separated by a finite cutoff.

For success, (5) gives the factor $9/4$. On a quiet exception $1-y=1\le2(1-r)$ because $n\ge1$. The logarithmic difference is thus at most $\log(9/4)/n$ on every sufficiently late row. Finally

$$
0\le r-y\le\frac1{M+2}+\frac1{4M}+2^{-n^2}
$$

on those rows. This tends to zero along each path. The mixture bracket gives its two endpoint equivalences.

**What the mixture alone gives.** On the linear grid the floor $1/M$ forces both success exponents to be zero for $r$, $B_{\rm mix}$ and eventually sound $y$. On the exponential grid $S\le1-B_{\rm mix}\le\sqrt S$ leaves a genuine loss. The [equal mixture tables theorem](mixture-gap.md) has an array with exponents $\gamma$ for $S$ and $\gamma/2$ for $1-B_{\rm mix}$ at every positive rate. The numerical procedure uses the joint density vector and retains the true success exponent.

## 7. Precision and cost per cell

The analytical formula for $T$ has one parameterized one-observation integral, two Euclidean integrals of dimension $M$, $M$ nonnegative weights with one normalization, and two further real parameters. Screening introduces no further optimization. The pilot can scan $M(M-1)$ ordered pairs, keeping a single witness. For the cost statement take readings $p_{ij}=p^{\rm int}_{ij}/2^b$ with integer numerators in $[0,2^b]$. The test compares each numerator with the integer two. The schedule reserves $M^2(b+2)$ units for these comparisons at the chosen bit width in the mode without a promise. A quiet result uses no cumulative queries or tape.

For the active program put $U=(d+1)^2$, $V=(nd+1)^2$, $h=M\ell(d+2)$. The cumulative query budget, including preparation, is

$$
C_{\rm calls}=2M(M-1)U+Nn(M-2)\ell(d+2).
$$

The first term covers two endpoints per retained increment. The second covers binary searches inside blocks of $(d+2)^{M-2}$ codes. The forward recurrence has $(n+1)V$ positions per distinct pair. It does not materialize the $C$-entry distribution. All $N$ possible weight updates and the full $HBR$ tape are budgeted.

For the precise charge use the [execution schedule](execution.md#5-charges-on-every-tape) and its [definitions](../../Statement/ResourceSchedule.lean#L13-L46) with inputs $(n,M,b,K,Q)$. With $P=$ `operandBits`, the program charges at most $2\,\mathrm{units}$ on every tape, including rejections, and the charge weighted by $P^2$ is at most $2\,\mathrm{work}$. The reserve in `units` includes $P$ itself. The [indexed storage schedule](execution.md#6-integer-widths-and-storage) is

$$
\begin{aligned}
\mathrm{slots}&=M^2(3U+(n+2)V+1)+4(nd+1)+n+1,\\
\mathrm{store}&=(\mathrm{slots}+n(h+2)+M+U+V+N+1)P+HBR.
\end{aligned}
$$

These are arithmetic counters and a polynomial storage budget for shared tables and reusable registers. They supply neither a trace of peak allocation nor a bound on a particular compiler's running time. Charge pilot queries and comparisons separately from the active run. The costs of supplying the laws, evaluating the requested integrals and obtaining any promised scale are external.

**Substitution on the two grids.** Write $m=m_E(n,\gamma)$ or $m=m_D(n,\gamma)$, choose an integer $q\ge0$ and set $Q_m=440m^3+q$, $K_m=2Ln(n+1)m(m+1)$. Use $b_m=\ell(4m)+n^2+s_0$ without a promise or $b_m=b_0+2$ with one. Evaluate every quantity above at $(n,m,b_m,K_m,Q_m)$. In particular

$$
N_m=m^2Q_m^3+2K_mQ_m^2,\qquad
d_m=nQ_m\{\ell(Q_m)+(n+2)\ell(m)+nb_m\}.
$$

The verified polynomial bound on the sum of the schedule budgets uses one exponent $k$ independent of the path, rate and inputs. In the last two rows below the input to `allBudgets` is $(n,m,s_0,L,q)$ or $(n,m,b_0+2,L,q)$, respectively. It includes the relevant active schedule and a reserve for pilot comparisons.

| Quantity | Exponential | Linear |
| --- | --- | --- |
| Pilot queries, at most | $m_E(m_E-1)$ | $m_D(m_D-1)$ |
| Pilot fractional bits without a promise | $\ell(4m_E)+n^2+s_0$ | $\ell(4m_D)+n^2+s_0$ |
| First term of $N_m$ at $q=0$ | $440^3m_E^{11}$ | $440^3m_D^{11}$ |
| Budget bound without a promise | $(n+m_E+s_0+L+q+2)^k$ | $(n+m_D+s_0+L+q+2)^k$ |
| Budget bound with a promise | $(n+m_E+b_0+L+q+4)^k$ | $(n+m_D+b_0+L+q+4)^k$ |

Thus with fixed auxiliary inputs the budgets are polynomial in $n$ on the linear grid and allow exponential growth in $n$ on the exponential grid. Polynomial dependence refers to numerical parameters, including $L$ and extra precision $q$. A varying $b_0$ must also be charged. There is no assumed common bound on positive overlap scales without a promise.

## Formal record

The principal export is [`MinimaxTesting.classification`](../../Statement/Classification.lean#L28-L33) in `Statement.Classification` at `c81c698eaee5d2941acabf8dfbf2e80e3dec0e4b0e632a7cc30af03a31f07127`. The [log](../logs/classification-c81c698.log) records the frozen checks, transitive axiom audit, Lean acceptance and independent replay of 55,477 declarations. The [resolution](../../Statement/Resolution.lean#L15-L45) and [execution](../../Statement/Execution.lean#L164-L172) conjuncts supply the following results at that revision. All names have prefix `MinimaxTesting`.

| Manuscript | Exported scope and proof declarations |
| --- | --- |
| Theorem 1 | [Pilot.ScreenClaims](../../Statement/Execution.lean#L39) and `Pilot.Joint` via [Pilot.screen](../../Statement/PilotScreen.lean#L43), [Pilot.promised and Pilot.joint](../../Statement/PilotJoint.lean#L41-L69). `DecisionClaims` via [Joint.fixed and Joint.free](../../Statement/JointDecision.lean#L66). |
| §3 inputs | [Joint.access](../../Statement/JointAccess.lean#L21), [Pilot.Replies](../../Statement/PilotProgram.lean#L28), [Prefix.digit](../../Statement/PushforwardGrid.lean#L27), [Prefix.cdf_bins](../../Statement/Pushforward.lean#L75), [Work.Radix.position and ordered](../../Statement/Radix.lean#L18), [Prefix.close](../../Statement/PrefixLaw.lean#L29), [Counts.Dyadic](../../Statement/Counts.lean#L65). |
| Theorem 2 | [Cap.AccuracyClaims](../../Statement/Execution.lean#L66) and [Work.ProgramClaims](../../Statement/Execution.lean#L119) via [Experiment.direct_score](../../Statement/DirectScore.lean#L19), [Prefix.precise_risk and precise_sampler](../../Statement/DirectRisk.lean#L15), [Cap.accurate_tree](../../Statement/DirectBudget.lean#L19), [Work.deliver](../../Statement/WorkDeliver.lean#L18). `PathClaims` via [Work.Path.delivered](../../Statement/PathDelivery.lean#L59). |
| Theorem 3 | [Joint.Sound, Certified, report_ok and positive_good](../../Statement/JointLaw.lean#L29-L78), [Joint.algorithm and Works](../../Statement/JointDecision.lean#L18), [Joint.joint_grid](../../Statement/JointGrid.lean#L34), [AllCells.confidence](../../Statement/AllCells.lean#L111). For the weaker numerical condition see [Pilot.Screened](../../Statement/PilotScreen.lean#L40), [FourierTests.Approved](../../Statement/ScorePrecision.lean#L12), [Pilot.screen_program](../../Statement/PilotJoint.lean#L28) and [Pilot.array_claim](../../Statement/PilotArray.lean#L70). |
| Theorem 4 | [AllCells.bounds and samples](../../Statement/AllCellsTests.lean#L33-L82) in `Joint.JointGrid`, [Transfer.finite](../../Statement/Transfer.lean#L38) and [FourierTests.enclosure](../../Statement/FourierTests.lean#L114-L116). Exact membership uses `Experiment.OrderClaims` via [Experiment.order_tests](../../Statement/OrderTests.lean#L44). |
| Theorem 5 | [Pilot.GridClaims](../../Statement/Execution.lean#L56) via [Pilot.screened_path and screened_grids](../../Statement/PilotLimits.lean#L13), [Pilot.tiny_exponent and small_matching](../../Statement/PilotDecay.lean#L15), [AllCells.BothGrids](../../Statement/AllCellsTests.lean#L113), [FourierTests.Tests](../../Statement/FourierTests.lean#L76), [Transfer.matching](../../Statement/Exponents.lean#L20). Applied in `Joint.JointGrid`. |
| §7 | [Resource.Input.simultaneous and pilot](../../Statement/ResourceShape.lean#L64), [Resource.Input.measured](../../Statement/ResourceBounds.lean#L95-L102), [Work.Path.execute and Billed](../../Statement/PathCharge.lean#L43), [Work.Path.Constraint](../../Statement/PathDelivery.lean#L19). |

The cell results and the implication for certified arrays are separate conjuncts. Theorem 3 instantiates the latter with the former. The following earlier exports supply the comparisons and component arguments used above.

| Use | Declaration, revision and log |
| --- | --- |
| §1 and Theorem 4 | [mixtureProof](../../Statement/Formal.lean#L13) at [`a0bfb55`](../logs/f1-a0bfb55.log), [FourierTests.synthesis](../../Statement/Synthesis.lean#L17) at [`01d1a31`](../logs/synthesis-01d1a31.log) |
| Theorems 1 and 2 | [Experiment.certified](../../Statement/Certified.lean#L13) at [`18ee791`](../logs/certified-18ee791.log) for the overlap inequalities |
| §2 limitation | [Precision.results](../../Statement/Precision.lean#L544), [Precision.reveal_eval](../../Statement/Precision.lean#L110) and [Realization.reveal_risk](../../Statement/Realization.lean#L75) at [`2c59026`](../logs/precision-2c59026.log) |
| Theorems 2–4 | [streaming](../../Statement/Streaming.lean#L15) at [`e6d5475`](../logs/streaming-e6d5475.log) and [computation](../../Statement/Computation.lean#L87) at [`4639118`](../logs/computation-4639118.log) for optimization, rounding, tape laws and the marginal tail bound |
| §6 mixture comparison | [Gap.recovery and Gap.linear_success](../../Statement/GapRecovery.lean#L77) at [`722fa9d`](../logs/gap-722fa9d.log) |

See the [attempt record](../attempts/W15_screenpaper_01.md) for commands and independent audits. No numerical experiment is used.
