# Independent audit of integer sampling and simultaneous validity

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [A12](A12_sampling_01.md) · [A13](A13_arithmetic_01.md) · [T20](T20_counts_01.md) · [T21](T21_coord_14.md) · [T22](T22_allcells_01.md)

## Assignment and history

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A15_coupling_01 / A15 |
| Agent and date claimed | coupling, 2026-12-21 |
| Starting revision | `54c140f05d54dbb90ba73d506348586e59ab617b0e2ade9c153f8c95dcbe20a8`, published at `5e4516b` |
| Scope | Independent reconstruction of T20–22, source inspection of the combined type, primary comparisons, exact diagnostics and cost audit. |
| Dependencies | Frozen [experiment](../../Statement.lean), [F1](F1_formal_01.md), [C1](C1_cert_01.md), [X2 and P1](../manuscripts/fourier.md), [I3](../manuscripts/mixture-gap.md), [T13–16](A12_sampling_01.md) and [T17–19](A13_arithmetic_01.md). Coordinator handles formal verification. |

All mathematical claims in this audit, including the derivations and cost estimates, are **sketch**. The diagnostic code checks particular instances only.

| ID | Label | Scope |
| --- | --- | --- |
| A15-I | sketch | For all fixed replies satisfying T20, the corrected letter, grouped, backward, terminal and pair choices admit the stated common integer scales and widths. T20's extra-bit rounding hypotheses suffice for a fixed raw oracle. |
| A15-R | sketch | For a positive row and any cap the unconditioned weights equal tape frequencies. For every frozen experiment satisfying the positive scale, fixed prefix and dyadic hypotheses of `finite_bits`, the capped good mass is at least $1-2/K$ for every integer $K>0$. |
| A15-P | sketch | On any given probability space, the T22 per-cell outer bounds imply the joint finite confidence and the almost sure eventual claim with the stated order of quantifiers. |
| A15-F | sketch | Under T22's approval hypothesis the joint event gives finite bounds and sample sets. The almost sure statement gives both growth laws and all positive real rates for one fixed array. |
| A15-C | sketch | With efficient radix ordering, a certified zero branch or positive scale and a fixed single-observation oracle, a shared integer implementation has polynomial overhead in $n,M,b,L$. The audited types leave executable costs open. |

| 2026-12-21 source | Attempted disproof | Outcome |
| --- | --- | --- |
| `d5bee7a` and `46621c7` | Decreasing replies, clipped half-ticks, empty slots and blocks, denominator bias, unequal ordered totals | The shift makes all increments nonnegative. Both orientations matter. |
| `37f5dff` | Positive choices entering zero rows, nonintegral scales, empty tapes, conditional selection bias | The row identity needs exact integers. Unconditional survival bounds withstand the tests. A conditional joint-law interpretation fails. |
| `54c140f` | Adversarial cross-cell dependence, unmeasurable failure sets, uncountably many rates and nonmonotone sample sets | The two-dimensional sum works for outer probability. One event controls a whole tail of rows. |
| `9e99e59` | Composition of the Lean hypotheses and costs of evaluating concealed sums | Component types agree in scope. They leave the law construction and actual cost bound separate. `Counts.rounding` at `46621c7` postdates this type. |

## A15-I. Integer construction

Use one fixed experiment at a valid $(n,M)$, mean law $\mu=M^{-1}\sum_iR_i$, and a fixed ordering for each pair. Let $C=(d+2)^M$, $t=2^s$, $D=t+2C$. For true cumulative probabilities $F_j$, a raw answer within $1/(2t)$ remains within that distance after clipping to $[0,1]$. Hence $A_j=\lfloor t\,\mathrm{clip}(x_j)+1/2\rfloor$ lies in $[0,t]$ and $|A_j-tF_j|\le1$. For exact raw probabilities truncation also works. Impose $A_0=0,A_C=t$ independently. This includes $s=0$ and a singleton law. There is no normalized law on zero slots. The more general shift $e\in[0,1/2]$ under error $e/t$ gives $-1<A_j-tF_j\le 2e$.

Even taking **any** such integer ticks within one tick of truth, the corrected prefix $P_j=A_j+2j$ satisfies
$$
P_0=0,\qquad P_C=D,\qquad v_i=P_{i+1}-P_i\ge t(F_{i+1}-F_i)\ge0 .
$$
Thus the shifted probabilities are $v_i/D$ and may have odd reduced denominators. For a retained bin $k$ occupying $[l,r)$ the global restricted prefix is $P_{\min(r,\max(l,j))}-P_l$. Its consecutive differences vanish off that block. On the shortened domain use $P_{l+j}-P_l$. Both totals are $g_k=P_r-P_l$, also valid when $l=r$. Only a positive total permits sampling. Repeated thresholds require the *first strictly greater* prefix, since any threshold equal to a plateau skips the plateau. For efficient access put the selected digits first. With $a=d+2$, the block begins at $a^{M-2}(a(k_1+1)+k_2+1)$ and has length $a^{M-2}$, one when $M=2$. This is the [ordered case](../../Statement/ConvolutionPair.lean#L44-L59) of a more general theorem about arbitrary codes.

For each distinct ordered pair form the integer polynomial $G(X,Y)=\sum_k g_k X^{k_1}Y^{k_2}$. Dropped letters have zero tilt. Consequently $G(1,1)\le D$ and need not equal $D$. Let $U_m(z)$ be the coefficient of $G^m$ at $z$, defined as zero at negative or out-of-box coordinates. Then
$$
\sum_z U_m(z)=G(1,1)^m\le D^m,\qquad
U_{m+1}(z)=\sum_k g_k U_m(z-k).
$$
The initial state has unit mass at $(0,0)$. These are integer counts of the table scaled by $D^m$. Skip negative predecessors before subtracting natural numbers. A positive backward choice has $g_k>0$ and $U_m(z-k)>0$, so it reaches a positive within-bin total and predecessor. For any compatible word at a positive endpoint the product of conditional probabilities collapses to $\prod_j v_{x_j}/U_n(z)$.

Put $J>0$, $\beta=J/(J+1)$, $E_0=(J+1)^{nd}$, $W=D^n E_0$. At state $z$ in the final box let $h=\max(z_1,z_2)$. Since $\beta\le1$ it is the **larger** exponent that gives the smaller product. The following rows use the indicated integer weights. $V_p$ is the sum of the terminal row for pair $p$.

| Choice | Frequency | Scale of unnormalized mass | Total upper bound |
| --- | --- | --- | --- |
| Pair $p$ | $V_p$ off diagonal and zero on diagonal | $2W$ | $2WM^{n+2}$ |
| Endpoint $z$ | $U_n(z)M^n J^h(J+1)^{nd-h}$ | $W$ | $WM^n$ |
| Increment at depth $m+1$ | $g_k U_m(z-k)$ | $D^{m+1}$ | $D^{m+1}$ |
| Letter within block | $v_i$ on the block and zero elsewhere | $D$ | $D$ |

Indeed the endpoint multiplier is at most $E_0M^n$. Ordered weights include a half, so $A'=\mathrm{P.mass}=\sum_{i\ne j}V_{ij}/(2W)$ even for different corrections in opposite orders. Multiplying all four row probabilities gives the desired tilted product on every positive path. Any decoded coordinate has numerator zero if a digit is dropped, and otherwise $M^n J^u(J+1)^{nd-u}$ over $E_0$ for its own exponent sum $u$. This applies even to words outside the proposal's support. Scaling existentially by zero in the generic `Scaled` predicate yields no probability interpretation. The actual scales here are all positive.

Write $\ell(x)=1+\lfloor\log_2 x\rfloor$ for positive integers and $\ell(0)=1$. Every total is bounded by $2^B$ for
$$
B=1+n(s+2+M\ell(d+2))+nd\,\ell(J+1)+(n+2)\ell(M).
$$
Use $D\le 2^{s+2+M\ell(d+2)}$, $M,n\ge1$ and $2WM^{n+2}\le2^B$. The width for drawing below a positive total $T$ is $\lceil\log_2 T\rceil\le B$. Allow $B+1$ bits for storing an integer given only $T\le 2^B$.

## A15-R. Capped choices and the online event

For a positive row with total $T$, choose $V=2^{\lceil\log_2 T\rceil}$. Among $V^R$ equally likely tapes of $R$ blocks, exactly $(V-T)^R$ fail. A threshold below $T$ occurs first at block $j+1$ on $(V-T)^jV^{R-1-j}$ tapes. The copies count is independent of the threshold, and all thresholds partition the retained tapes. Thus each outcome of integer weight $w_i$ has unconditioned probability
$$
\rho(T)\frac{w_i}{T},\qquad
\rho(T)=1-(1-T/V)^R\in[1-2^{-R},1].
$$
At $R=0$ no draw succeeds, even for $T=1$. At $T=1,R>0$ zero random bits suffice. At $T=0$ the source assigns a survival factor of one for algebraic convenience. Zero-mass choices vanish and such rows are unreachable after a positive choice. The interpretation of `retain` as tape survival uses the integral scaling in A15-I. The abstract `capped` inequality allows arbitrary natural scales with a floor because it only needs a factor in the indicated interval.

With fresh independent blocks at every choice, the mass of a complete unflagged path equals its ideal mass times the product of its row survival factors. One can reserve $R$ blocks of $B$ bits per depth, reading the first $\lceil\log_2 T\rceil$ bits of each block. After conditioning on the past, each possible shorter string has the same number of extensions. This justifies adaptive widths in the sketch. Combining identically decoded atoms by summation preserves the bounds. A proposal uses two initial choices and two per letter. For $N$ stages and $H=N(2n+2)$, every nonnegative terminal test has capped expectation between $(1-2^{-R})^H$ times its ideal expectation and its ideal expectation. This path argument independently recovers the induction in `Covers`. Normalizing by whole-run survival need not recover the ideal law. The exact diagnostic below witnesses the bias in a test of the decoded vectors themselves.

For the positive cell let one distinct pair have single-draw overlap at least $2^{-b}$ with $b\in\mathbb N$. Integrating the product of minima gives total product overlap $A\ge 2^{-bn}$. For every integer $K>0$ set
$$
\begin{aligned}
Q&=440M^3,\quad J=nQ,\quad \eta=1/Q,\quad l=\ell(Q)+(n+2)\ell(M)+bn,\\
d&=Jl,\quad s=\ell(6n)+M\ell(d+2)+l,\quad N=M^2Q^3+2KQ^2,\\
R&=\ell(KH).
\end{aligned}
$$
These are the actual T19 and T21 choices. The last can exceed the ceiling logarithm by one at powers of two. Bernoulli's inequality gives $\beta^J\le1/2$ and $\beta^n\ge1-1/Q$. Both $M^{n+2}\beta^d$ and $6nCM^{n+2}2^{-s}$ are bounded by $\eta 2^{-bn}$. The horizon satisfies $N\eta^3/M\ge M\ge\log M$. By [T19](../../Statement/SamplingBudget.lean#L41) and the [ideal-law audit](A13_arithmetic_01.md), $A'>0$ and the ideal failure probability is at most $2Q^2/N\le1/K$. At accumulated cost $x$ the output is $y=\max(0,A'(x/N-44\eta))$. The predicate [good](../../Statement/SamplingRisk.lean#L13) includes approval for the actual risk and mixture. It is used in the proof and need not be evaluated by the algorithm. For its indicator,
$$
1-\mathrm{run}_{\rm capped}(\mathrm{good})
\le 1-\mathrm{run}_{\rm ideal}(\mathrm{good})+1-(1-2^{-R})^H
\le 1/K + H2^{-R}\le 2/K .
$$
The ideal complement identity uses total mass one. The left side counts both flags and unapproved or otherwise bad completed outputs. At $K\le2$ this upper bound alone gives no positive lower guarantee. The global budget below always exceeds two. In the separate all-zero off-diagonal case [no_pair](../../Statement/SamplingScale.lean#L35) gives risk zero and approval at output zero. The correction can produce positive mass even under disjoint true supports, so testing $A'$ for zero is unsafe.

## A15-P. Outer probability and the array

Fix an integer $L\ge1$, any one probability space and failure sets $F_{nM}$ for valid $n\ge1,M\ge2$. The sole probability premise is $P^*(F_{nM})\le2/K$ for
$$
K=2L n(n+1)M(M+1).
$$
On rectangles $d\le n\le h$, $e\le M\le j$ with $d\ge1,e\ge2$ the sum of the bounds is
$$
\frac1L\left(\frac1d-\frac1{h+1}\right)\left(\frac1e-\frac1{j+1}\right).
$$
By nonnegativity this controls the countable sum on the infinite rectangle by $1/(Lde)$. Countable subadditivity applies directly to outer probability. No continuity from below for arbitrary nonmeasurable sets is needed. At $d=1,e=2$ the complement of a measurable hull of the union has probability at least $1-1/(2L)$ and avoids all failures. For total tolerance $0<\xi<1$, $L=\lceil 1/(2\xi)\rceil$ suffices. Disjoint intervals of lengths $2/K$ can attain the aggregate bound given only the marginal constraints.

The event that infinitely many rows contain a failure is included in every rectangle union with $e=2$. Its outer probability is zero by letting $d$ increase. Thus almost surely there is a row cutoff, uniform in $M$, beyond which every valid cell succeeds. This permits finite early failures. For example, one can take a single failure set of probability $1/(12L)$ at $(1,2)$ and all other failure sets empty. This rules out inferring almost sure success *at every cell* from these premises. Neither result requires independence between cells. Independence used inside one execution is a separate assumption.

## A15-F. Scope against the frozen tests

Use a single arbitrary array of experiments for both growth laws and every rate. The experiment, measurable space and dominator can vary by cell. Let $r=e_n^\star$, $B_*$ be the full mixture with every weight including zero, both directions and all orders per summand, and $t$ the Fourier score. Off the failure sets T22 requires an [Approved](../../Statement/ScorePrecision.lean#L12) witness with $0\le t-y\le r/(4M)$. This is existential at fixed $n,M,r,B_*,y$. It does not identify a unique law or score witness.

Using only $t\ge(1-1/(M+2))r$, $t\le r$ and the uniform guessing bound $S=1-r\ge1/M$, set
$$
g=\frac1{M+2}+\frac1{4M},\qquad c=1-g\ge5/8.
$$
Then $cr\le y\le r$. Independently of the Lean margin calculation, $g(1+\sqrt M)\le1$. Check $M=2,3$ directly. For $M\ge4$, $1+\sqrt M\le 3M/4$ and $g\le 5/(4M)$. Thus $c\ge1/(1+\sqrt S)$, so $y\ge1-\sqrt S$. Also $r/S\le M-1$ gives $1-y\le[1+(M-1)g]S\le(9/4)S$. In particular the finite sample comparison includes exact zeros.

| Test | Full mixture versus $r$ | Output on the simultaneous event, also eventually almost surely for limits |
| --- | --- | --- |
| Every valid finite cell | [F1](../manuscripts/mixture.md) gives $1-\sqrt S\le B_*\le r$. | $1-\sqrt S\le y\le r$ and directly $1-\sqrt{1-B_*}\le y\le1-(1-B_*)^2$. Both outputs lie in $[0,1]$. |
| Error exponent | For exponential and linear growth separately, both lower and upper limits agree with those of $r$. | Same on each grid. All three vanish together at zero error, giving infinite decay there. Otherwise the normalized negative logs differ by at most $\log(2)/n$. |
| Success exponent | [I3](../manuscripts/mixture-gap.md) allows a factor-two loss under exponential growth. Under linear growth both limits are zero. | On the exponential grid both lower and upper limits agree with those of $S$ by the factor $9/4$. On the linear grid both are zero by $S\ge1/M$. No general equality with the success exponent from $B_*$ follows. |
| Rate sets and endpoints | Both endpoint sets agree with $r$ separately under each growth law by the finite sandwich. | For each law and every positive $\gamma$, $0\le r-y\le g\to0$. This gives both endpoint equivalences with $r,B_*$ including boundaries, and every intermediate limit and nonconvergence of $r$ is shared by $y$. |

The almost sure quantifier precedes the two grid choices and **all** positive rates. Both $m(n)=\lceil e^{n\gamma}\rceil$ and $m(n)=\lceil n\gamma\rceil$ tend to infinity. Each eventually avoids invalid cells and the one tail cutoff works for the entire array. There is no union over an uncountable set of rates. Different experiments at a common $(n,M)$ for different $\gamma$ would invalidate that inference. No interval property is needed. For initial or final rate intervals one recovers the respective supremum or infimum and tests endpoint membership directly. Empty and disconnected sets remain possible as in [X2](../manuscripts/fourier.md).

On the joint finite event the following tests hold for every $\varepsilon\in(0,1)$.

| Target | Sufficient | Necessary | Gap in score thresholds |
| --- | --- | --- | --- |
| $r\le\varepsilon$ | $y\le c\varepsilon$ | $y\le\varepsilon$ | $g\varepsilon$ |
| $r\ge1-\varepsilon$ | $y\ge1-\varepsilon$ | $y\ge\max(c(1-\varepsilon),1-9\varepsilon/4)$ | $\min(g(1-\varepsilon),5\varepsilon/4)$ |

These follow by rearrangement with $c>0$. The alternative square-root thresholds for $B_*$ and $y$ are also in [Bounds](../../Statement/AllCellsTests.lean#L33). For either grid or any label path, restrict to valid indices. The sufficient sets are contained in the target sets which are contained in the necessary sets. The same holds after passing to indices from which every later valid index is in the corresponding set. Empty necessary sets preclude the target. An empty sufficient set leaves it undecided. The first actual qualifying index and the first permanent index can differ or fail to exist. Neither interval membership in a score gap nor a uniform bound on separation in sample indices is settled.

## A15-C. Cost and recovery

For numerical evaluation assume a fixed deterministic oracle for joint cumulative events of the $M$ density codes on **one observation** under $\mu$, with certified absolute error $2^{-(s+1)}$ and rational responses of $O(s+1)$ bits. The [rounding theorem](../../Statement/CountsRounding.lean#L84) controls accuracy for real inputs. It does not bound the cost of obtaining or representing them. Fresh random bits must be independent of the reply function. Answers selected after seeing the random trajectory may fail to correspond to this model. A radix predicate can be described by indices, a pair and grid parameters. It compares each density with $O(\ell(d+2))$ grid thresholds by bisection. Exact comparisons at atoms and evaluation of these integrals are charged separately. With access via the component laws one mean-law prefix can instead use $M$ responses, e.g. at common dyadic precision, averaged before rounding. The diagonal replies required by `close` can be completed mathematically and are never drawn.

At zero overlap use a certificate. Alternatively, under a promise of either zero or some overlap at least $2^{-b}$, query all distinct pairs to absolute error $2^{-b-2}$. A reply at least $3\cdot2^{-b-2}$ identifies a witness at scale $b+1$. If none meets that threshold the promise implies zero. With a separate zero test one can search the positive branch at increasing precision, in $O((b+1)M^2)$ overlap calls. A priori $b$ can be arbitrarily large at fixed $n,M$. These are sufficient inputs for this procedure. No lower bound for all approaches follows.

For each pair store $(d+1)^2$ block totals by two endpoint queries per block. Write $a=d+1$, $S_0=nd+1$, $I=1+M\ell(d+2)$. The $n+1$ layers contain at most $(n+1)S_0^2$ entries with at most $a^2$ summands each. Precompute powers up to $nd$. Within a selected block each letter needs at most $\lceil\log_2((d+2)^{M-2})\rceil$ new prefix queries by bisection. Rejected integer trials need no new prefixes. Use ordinary cumulative sums for the other three choices. A single trajectory uses at most $HRB$ fair bits and can discard each used block. Keeping all tapes adds their storage. A direct expansion of the flat auxiliary law would use $M^2 C^n$ terms per proposal, and expanding the nested `run` across trajectories is unnecessary. The theorem allowing arbitrary code permutations gives no succinct description of such permutations.

Here is one conservative bit estimate with indexed arrays, schoolbook multiplication, and sharing as in [A13-G](A13_arithmetic_01.md). Put
$$
P=B+1+\ell(K)+\ell(N),\quad p=M+2,\quad h=\ell(MQ^2),\quad
u=\ell(2M^2Q^4),\quad Z=p^2(P+Nu)+N^2u .
$$
$P$ suffices up to constant factors for sampler words, addresses and indices. A gain comparison raises controlled integers to powers up to $p(p-1)$. Each stage multiplies the current integer weight total by at most $2M^2Q^4$, costing $O(Nu)$ bits over all stages for a single running weight. Unreduced stage denominators multiplied into the running sum require $O(N^2u)$ bits. $Z$ also covers final multiplication by $A'$ and division by $N$. With cached sums and binary powering, sufficient work and working memory outside the oracle in bit operations and bits respectively are
$$
\begin{aligned}
& O\!\left(P^2[M^2(n+1)S_0^2 a^2+
 N(M^2+S_0^2+n(a^2+M+I+R))]+NZ^2[M^2+Mh\log(2p)]\right),\\
& O\!\left(P[M^2(n+1)S_0^2+I]+MZ\right).
\end{aligned}
$$
The stage term includes the $M^2$ pair minima for the gains, the $h$ powered comparisons per coordinate, updates and exact averaging. This accounts for an implementation that transmits index queries to the specified oracle. Additional oracle preparation, representation and evaluation costs must be added.

For fixed $\gamma>0$ put $x=e^{n\gamma}$, $z=n\gamma$. Subscripts denote evaluation at the corresponding ceiling. All upper bounds below apply eventually. The scale $b$ can depend on the cell.

| Quantity | General | Exponential | Linear |
| --- | --- | --- | --- |
| Exact [X2](../manuscripts/fourier.md) expression | One parameterized observation integral and two $M$-dimensional Euclidean integrals, $O(M)$ summands | $O(x)$ summands, dimensions $\lceil x\rceil$ | $O(z)$ summands, dimensions $\lceil z\rceil$ |
| Parameters, constraints | $M$ simplex variables and $M+1$ constraints. X2 adds two scalar parameters. | $\lceil x\rceil,\lceil x\rceil+1$ plus X2 scalars | $\lceil z\rceil,\lceil z\rceil+1$ plus X2 scalars |
| Depth $d$ | $O(n^2 M^3(b+\log M))$ | $O(n^2 x^3(b+n\gamma))$ | $O(n^2 z^3(b+\log z))$ |
| Precision $s+1$ | $O(I+n(b+\log M)+\log(2n))$ | $O(I_x+n(b+n\gamma)+\log(2n))$ | $O(I_z+n(b+\log z)+\log(2n))$ |
| $K$ | $\Theta(Ln^2M^2)$ | $\Theta(Ln^2x^2)$ | $\Theta(Ln^2z^2)$ |
| $N$ | $\Theta(M^{11}+Ln^2M^8)$ | $\Theta(x^{11}+Ln^2x^8)$ | $\Theta(z^{11}+Ln^2z^8)$ |
| $R$ | $O(1+\log(LnM))$ | $O(n+\log L)$ | $O(1+\log(Ln))$ |
| Prefix integrals | $O(M^2a^2+NnI)$ | $O(x^2a_x^2+N_x nI_x)$ | $O(z^2a_z^2+N_z nI_z)$ |
| Table entries | $O(M^2(n+1)S_0^2)$ | $O(x^2(n+1)(nd_x+1)^2)$ | $O(z^2(n+1)(nd_z+1)^2)$ |
| Work and space outside the oracle | Polynomial in $n,M,b,L$ | $\exp(O(n\gamma))$ times a polynomial in $n,b,L$ | Polynomial in $n,b,L$ |

The numerical tables grow with $n$ at fixed $M$. The analytically bounded expression is X2. Scalar query counts for approximating its parameterized integral are a different issue. The sampled evaluation uses the power identity, with neither product-space quadrature nor optimization of the original risk. The estimates are per requested cell and polynomial in inverse confidence error. They give no finite execution that lists an infinite array and no deterministic numerical certificate for an observed answer.

## Comparison with primary literature

* [Saad, Freer, Rinard and Mansinghka, section 4, Algorithm 3, lines 1–5](https://arxiv.org/pdf/2003.03830#page=5) give the same uncapped dyadic rejection and strictly upper prefix lookup. The capped counts follow by partitioning tapes at the first acceptable block. The full adaptive survival argument is a further calculation.
* [Heng, Jacob and Ju, Appendix A, equations (8)–(11)](https://arxiv.org/pdf/2012.03103#page=9) give a conditional sampling decomposition from a scalar Bernoulli sum table. The paired integer exponents, discarded letters, random tilted endpoint and unequal ordering corrections are additional here.
* [Bhattacharyya et al., Theorem 5 and Remark 12](https://arxiv.org/pdf/2502.10527#page=4) give a deterministic approximation for pair similarity under explicit product components, including scaled products. That result does not supply the joint decoded vector or the present cumulative oracle.
* [Howard, Ramdas, McAuliffe and Sekhon, Theorem 1 and Appendix A.1, equation (46)](https://arxiv.org/pdf/1810.08240#page=26) use summable budgets over epochs and restrict the sum to a tail for their time-uniform boundary. Here the two integer dimensions directly index arbitrary failure sets. The confidence calculation is an elementary consequence of subadditivity and telescoping. No boundary-crossing model or novelty claim is needed.

## Independent exact diagnostics

Run the following from the repository root with Python 3. The first loop challenges clipping, nearest rounding and exact truncation, reporting counts of cases and equality at one tick. The second part uses all six ordered pairs of a three-label, four-atom law. The grid is intentionally small to allow exhaustive enumeration. Here $J=1,d=1,s=3,n=2$ exercise the generic row, prefix and cap identities. They do not meet T19's accuracy hypothesis. Each pair's raw dyadic replies use the allowed full-tick errors, which can be larger than a nearest-rounded oracle would produce. The second line reports zero slots, strict decreases in raw replies, ordered terminal totals, $A'$ and $B$.

The direct path enumeration compares all $6\cdot27^2$ masses with the integer convolution and capped backward sampler. For small rows it additionally enumerates every tape. The two-draw adaptive test adds the first coordinate of the first decoded numerator vector to the coordinate of the second selected by the first vector's earliest maximum, then tests for a sum at least 36. This is a test of the draw composition, outside the specialized T19 optimizer. Line three gives the positive path count, ideal test probability, and the floors in millionths of one-draw survival, two-draw unconditioned test mass and test probability conditional on both draws succeeding. Each floor bounds the value between that multiple of $10^{-6}$ inclusive and the next exclusive. The conditional bias check uses exact fractions.

The last loops check the T19–22 budgets in three finite rectangles and the scalar inequalities at surrogate endpoint values $y=\max(cr,1-9(1-r)/4)$ and $y=r$, including ties. They print the rectangle sums and the number of threshold tests. These checks make no assumption that every surrogate endpoint is realized by a sampling experiment.

```sh
python3 - <<'PY'
from fractions import Fraction as F
from itertools import product, permutations, accumulate, pairwise
from collections import Counter
from bisect import bisect_right

count = ties = 0
for s in range(6):
    t = 2**s
    for j, k in product(range(8*t+1), range(-4,5)):
        f = F(j,8*t)
        x = F(j+k,8*t)
        z = min(1,max(0,x))
        a = int(t*z+F(1,2))
        assert 0 <= a <= t and abs(a-t*f) <= 1
        assert 0 <= t*f-int(t*f) < 1
        count += 1
        ties += abs(a-t*f) == 1
print(count,ties)

# Four atoms of equal mean-law probability. Rows are twice their densities.
M,n,d,s,J,R = 3,2,1,3,1,4
t,C = 2**s,(d+2)**M
D = t+2*C
E = (J+1)**(n*d)
W = D**n*E
B = 1 + (s+2+(d+2).bit_length()*M)*n + (J+1).bit_length()*n*d + M.bit_length()*(n+2)
X = [(2,2,2),(3,3,0),(3,0,3),(0,3,3)]
assert all(sum(a)==6 for a in X) and all(sum(a)==8 for a in zip(*X))
codes = [(int(a==3)*2,int(b==3)*2,int(c==3)*2) for a,b,c in X]
slots = list(product(range(3),repeat=M))
increments = list(product(range(d+1),repeat=2))
states = list(product(range(n*d+1),repeat=2))
pairs = list(permutations(range(M)))
num,grp,top,flat,data = {},{},{},Counter(),{}
zeros = falls = 0
for h,p in enumerate(pairs):
    enc = Counter(slots.index(tuple(x[i] for i in p)) for x in codes)
    truth = list(accumulate([2*enc[i] for i in range(C)],initial=0))
    raw = [min(t,max(0,a+(-1)**(h+j))) for j,a in enumerate(truth)]
    raw[0],raw[-1] = 0,t
    falls += sum(a>b for a,b in pairwise(raw))
    prefix = [v+2*j for j,v in enumerate(raw)]
    v = num[p] = [b-a for a,b in pairwise(prefix)]
    zeros += v.count(0)
    assert min(v)>=0 and sum(v)==D
    g = grp[p] = {}
    for k in increments:
        l = 3*(3*(k[0]+1)+k[1]+1)
        q = [prefix[l+j]-prefix[l] for j in range(4)]
        assert q == list(accumulate(v[l:l+3],initial=0))
        g[k] = q[-1]
        for b in range(q[-1]):
            assert l+bisect_right(q,b)-1 == bisect_right(prefix,b+prefix[l])-1
    top[p] = Counter()
    for a,b in product(increments,repeat=2):
        u = tuple(i+j for i,j in zip(a,b))
        top[p][u] += g[a]*g[b]
    assert sum(top[p].values()) == sum(g.values())**n <= D**n
    for u in states:
        top[p][u] *= M**n * J**max(u)*(J+1)**(n*d-max(u))
    assert sum(top[p].values()) <= W*M**n
    for a,b in product(range(C),repeat=2):
        # Direct products on denominator E, decoding 0, 3, 3/2.
        z = tuple((0,6,3)[x]*(0,6,3)[y] for x,y in zip(slots[a],slots[b]))
        assert max(z) <= E*M**n
        data[p,a,b] = tuple(z[p.index(i)] for i in range(3))
        flat[p,a,b] = v[a]*v[b]*min(z[:2])
    assert sum(top[p].values()) == sum(z for (q,a,b),z in flat.items() if q==p)
tot = sum(flat.values())
assert 0<tot<=2*W*M**(n+2)<=2**B
print(zeros,falls,[sum(top[p].values()) for p in pairs],F(tot,2*W),B)

# Count tapes by their first accepted block, enumerating short rows directly.
def row(weights):
    A = sum(weights.values())
    assert A>0 and min(weights.values())>=0
    width = (A-1).bit_length()
    V = 2**width
    assert width<=B and A<=V<2*A
    m = sum((V-A)**j*V**(R-1-j) for j in range(R))
    hist = {i:F(w*m,V**R) for i,w in weights.items() if w}
    if V<=8:
        q = list(accumulate(weights.values()))
        c = Counter()
        for u in product(range(V),repeat=R):
            j = next((i for i in u if i<A),None)
            if j is not None:
                c[list(weights)[bisect_right(q,j)]] += 1
        assert hist == {i:F(v,V**R) for i,v in c.items()}
    assert 1-sum(hist.values()) == F(V-A,V)**R <= F(1,2**R)
    return hist

path = Counter()
for p,pp in row({p:sum(top[p].values()) for p in pairs}).items():
    g = grp[p]
    def letters(k):
        return row({i:w for i,w in enumerate(num[p])
                    if slots[i][:2]==(k[0]+1,k[1]+1)})
    for u,pu in row(top[p]).items():
        prev = {k:tuple(i-j for i,j in zip(u,k)) for k in g}
        for k,pk in row({k:g[k]*g.get(prev[k],0) for k in g}).items():
            j = prev[k]
            pj = row({j:g[j]})[j]
            for (a,pa),(b,pb) in product(letters(k).items(),letters(j).items()):
                path[p,a,b] += pp*pu*pk*pa*pj*pb
phi = 1-F(1,2**R)
for x,m in flat.items():
    assert phi**6*F(m,tot) <= path[x] <= F(m,tot)
survive = sum(path.values())
assert any(path[x] != F(m,tot)*survive for x,m in flat.items())
def test(law):
    by = Counter()
    for x,mass in law.items():
        by[data[x]] += mass
    return sum(m*v for u,m in by.items() for z,v in by.items()
               if u[0]+z[u.index(max(u))]>=36)
ideal = test(flat)/F(tot**2)
capped = test(path)
assert phi**12*ideal <= capped <= ideal and ideal-capped <= F(12,2**R)
assert capped!=ideal*survive**2
print(len(path),ideal,*(int(x*10**6) for x in (survive,capped,capped/survive**2)))

for L,h,j in ((1,1,2),(3,4,2),(17,8,13)):
    cells = 0
    for n,M in product(range(h,h+13),range(j,j+20)):
        K = 2*L*n*(n+1)*M*(M+1)
        Q = 440*M**3
        N = M*M*Q**3+2*K*Q**2
        H = (2*n+2)*N
        R = (K*H).bit_length()
        assert F(2*Q**2,N)+F(H,2**R)<=F(2,K)
        cells += F(2,K)
    assert cells == (F(1,h)-F(1,h+13))*(F(1,j)-F(1,j+20))/L < F(1,L*h*j)
    print(cells)

checks = 0
for M in range(2,53):
    c = 1-F(1,M+2)-F(1,4*M)
    for i in range(33):
        r = F(i*(M-1),32*M)
        lo = max(c*r, 1-F(9,4)*(1-r))
        for y in (lo,r):
            assert 0<=y<=r and (1-y)**2<=1-r
            for eps in (F(0),F(1),r,1-r,y,1-y,F(1,3),F(1,2)):
                assert not y<=c*eps or r<=eps
                assert not r<=eps or y<=eps
                assert not 1-eps<=y or 1-eps<=r
                assert not 1-eps<=r or max(c*(1-eps),1-F(9,4)*eps)<=y
                checks += 1
print(checks)
PY
```

Python 3.14.10, exit 0.

```text
4590 63
63 66 [9801, 10089, 9801, 10089, 9801, 10089] 29835/15376 35
339 248129/439569 956479 522622 571263
65/154
65/2244
5/23562
26928
```

## Formal source map

The links identify the exact types. For each row use `bash scripts/verify.sh theorem Statement.X MinimaxTesting.Y` with the indicated module $X$ and declaration suffix $Y$, at its recorded source revision using the [pinned setup](../ENVIRONMENT.md). The coordinator owns builds, transitive axiom lists, kernel checks, logs, exits and clean repeats. None was run for A15. All those fields remain pending here. A15-C, the independent derivations and the diagnostic code are outside the combined replay scope.

| Claim | Exact type | Revision | X | Y |
| --- | --- | --- | --- | --- |
| A15-I | [Corrected counts and all integer rows](../../Statement/CountsResult.lean#L13-L67) | `d5bee7a` | CountsResult | Counts.guarantees |
| A15-I | [Truncation and rounded replies](../../Statement/CountsRounding.lean#L84-L91) | `46621c7` | CountsRounding | Counts.rounding |
| A15-I | [Decoded data](../../Statement/CapData.lean#L18-L23) | `37f5dff` | CapData | Cap.word_data |
| A15-R | [Positive row tape probabilities](../../Statement/CapRows.lean#L11-L19) | `37f5dff` | CapRows | Cap.tape_row |
| A15-R | [Backward comparison](../../Statement/CapSteps.lean#L48-L51) | `37f5dff` | CapSteps | Cap.back_bound |
| A15-R | [Full proposal comparison](../../Statement/CapProposal.lean#L32-L35) | `37f5dff` | CapProposal | Cap.draw_bound |
| A15-R | [Good event deficit](../../Statement/CapRun.lean#L52-L55) | `37f5dff` | CapRun | Cap.failure |
| A15-R | [Abstract cap and horizon](../../Statement/CapBudget.lean#L29-L45) | `37f5dff` | CapBudget | Cap.capped |
| A15-I,R | [Dyadic positive-scale guarantee](../../Statement/FiniteBits.lean#L17-L43) | `37f5dff` | FiniteBits | Cap.finite_bits |
| A15-P | [Confidence and tail](../../Statement/AllCells.lean#L111-L120) | `54c140f` | AllCells | AllCells.confidence |
| A15-P,F | [Conditional array theorem](../../Statement/AllCellsTests.lean#L130-L150) | `54c140f` | AllCellsTests | AllCells.guarantees |
| A15-I,R,P,F | [Six conjuncts](../../Statement/ComputationBase.lean#L188-L192) | `9e99e59` | ComputationBase | computation_base |

## Outcome and next actions

I found no unresolved mathematical objection to the stated conditional targets. At `9e99e59` the combined theorem separately exposes the sampling and ideal arithmetic claims, integer rows, row tape identity, capped good-mass bound and the array implication. It does not instantiate the probability-space hypotheses, exhibit the whole finite adaptive random execution, incorporate the later rounding theorem or prove runtime. Include `Counts.rounding` at `46621c7` in a subsequent target or replay it separately.

The follow-ups [T23](T23_allcells_02.md), [T24](T24_coord_15.md) and [T25](T25_tapes_01.md) address joint laws, complete terminal masses including failure and adaptive tape semantics. Audit their links separately. [T26](T26_coord_16.md) should establish that the tree presented to the tape theorem realizes the actual sampler. Its computational cost must be assessed without expanding that tree. A common uniform variable suffices for an existence argument on finite output laws. Its use alone supplies no efficient algorithm for constructing the output distribution. The cost of arbitrary one-observation oracles and scale certification, deterministic guarantees and final validation remain separate. No impossibility or closure of the full brief is claimed.
