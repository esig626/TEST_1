# A14. Independent review of the geometric obstruction

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [Reviewed attempt](I18_correlated_01.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A14_geometric_01 / A14 |
| Agent and date claimed | geometric, 2026-12-21 |
| Starting revision | 79c5e5c34bde7c04a5cb4725f2241d23f6e8b07e8c4b88d476357b07cf0c9e2a |
| Claim published | `d4e3b5d` |
| Exact question and method | Independently test I18 at `3907994b7c2237172150cc49a8ffeb9030e0ebc6fd76138563302dc537650bd2`, including the hidden permutation, growth laws, query quantifiers and cost. Reconstruct the proof, challenge each step and compare with the literature. |
| Dependencies and their verification status | I18 is a sketch. [F1](F1_formal_01.md), [I3](I3_formal_02.md) and [X1](X1_coord_01.md) are used in their recorded verified scopes for benchmark comparisons. No new kernels run. |

**Verdict.** I find no mathematical counterexample to I18-G,F,S,P,E,H or the per-procedure version of Q. The observation-dependent statement requires the quantifiers below. A single pair cannot agree on all measurable tests of the observation and even one density. The conclusions concern label arity, leaving polynomially many unrestricted scalar probes open. I give a stronger endpoint obstruction and two ways to recover information on the geometric promises.

## Claims

Each new derivation below is a **sketch**, including the refinements. Write $R=e_n^\star$ for the original unrestricted risk. Use a prime power $q\ge128$, odd vector rank $d\ge5$, $L=(q^d-1)/(q-1)$, $C=q^{d-1}+1$, $N=LC$, $p=1/(q^{d-2}+1)$ and $G=2\prod_{a=1}^{d-1}(q^a+1)$. Write $D$ for the uniform law on one system of generators and $U$ for both together, uniformly. A mask is its set of projective points. Here $G_m$ below is the number of generators at rank $m$, so $G_d=G$. Use the designs and parameters in [I18](I18_correlated_01.md), with $B_l=\binom nl\rho^l(1-\rho)^{n-l}$.

| Claim | Exact scope | Label | Evidence and dependencies |
| --- | --- | --- | --- |
| A14-F | For every $n\ge2$ the I18-F inequalities hold for $M\ge N$ and the I18-S inequalities for $M\ge32L^6$. No common finite answer exists under the Q access below. | sketch | Independent derivation of G,F,S,Q |
| A14-P | I18-P holds for any prescribed integer cap $k(n,M)\ge0$ satisfying $k=o(\log M)$ on each of the two grids for every fixed positive rate. The arrays are chosen once per cap and, for observation-dependent calls, per procedure. | sketch | A14-F estimates with a free choice of rank |
| A14-E | At fixed $q,d$ in I18-E, both success exponent limits exist on both grids. On the exponential grid even the allowed exponent intervals of the full mixture are disjoint. | sketch | A14-F, Poisson limit, F1 |
| A14-H | On either reference trace in I18-H, greedy search suffices for the common answer. For every matched $P$ on the U trace the minimum TV distance to a law on an intersecting family is exactly $1/2$. | sketch | I18-G and the point and pair trace |
| A14-R | In the single-block direct mask model with known public components, matching **all** the density probes of arity at most $d-1$ forces a mixture of the two uniform system laws. One additional basis event recovers the coefficient with exact answers. | sketch | Connected graph of generators |
| A14-M | For U, D and their two-system mixtures, the direct and translated risks at all $n\ge1$ and $0<\rho<1$ admit the explicit power sums below. Product copies use the power of the direct success. | sketch | Subspace inversion and uniform success |

## Independent audit

### Geometry and finite comparison

For $Q(x,y)=x\cdot y$ there are $q^d+(q^d-1)q^{d-1}$ zeros, including the origin. Dividing the nonzero count by $q-1$ gives $N$. The polar bilinear form pairs the two coordinate copies perfectly. Totally singular spaces are self-orthogonal and have dimension at most $d$. To reduce a singular vector to $(e_1,0)$, swap the copies if necessary, change basis by $(A,A^{-T})$, then shear the second copy by $Sx$ with $S$ alternating and first column the negative of the new $y$. The first entry of this column is zero. This also works in even characteristic. The remaining basis vectors have first $y$-coordinate zero, and subtracting multiples of the first vector eliminates their first $x$-coordinate. Induction gives the reduction for every singular space. In particular, the quotient of its perpendicular space by that space is split of the residual rank.

Two generators are adjacent if their intersection is a hyperplane $H$ of each. The rank-one quotient gives exactly two extensions of $H$. For a generator $Z$, the kernel on the $H$ side of the pairing with $Z$ is $H\cap Z$, of dimension $j$, since $Z^\perp=Z$. The other kernel $Z\cap H^\perp$ has dimension $j+1$. Its image in $H^\perp/H$ lies on exactly one of the two singular lines. Hence the two neighbors meet $Z$ in dimensions $j,j+1$. From any $X\ne Z$ one may adjoin $z\in Z\setminus X$ to $X\cap z^\perp$ to increase the intersection dimension. This proves connectedness and the consistent parity coloring. Swapping the last pair of axes exchanges the colors and fixes the earlier axes. Conjugating by the reduction above fixes any prescribed singular space of dimension $<d$ pointwise while exchanging colors. Composing at the target of a point map gives transitivity within the color-preserving group.

Thus all inclusion events on a span of dimension below $d$ agree, even if some vector of the span has nonzero $Q$ (then both probabilities vanish). Apply this to **each subset** before inclusion–exclusion to handle arbitrary patterns. Double counting point incidences gives $G_d=C G_{d-1}$ and $G_1=2$. Given an included point, a second distinct point has conditional inclusion probability $p$ if collinear, zero otherwise, by the residual count. For two independent unconditional masks the intersection cardinality $K$ has mean $\mu=L/C$. Same-system pairs meet because $d$ is odd. Opposite-system pairs, if they meet, have at least $q+1$ points. Thus
$$
 a_D=\mu-1\le 1/(q-1),\qquad
 a_U=\mu-1+\Pr_U(K=0)\ge 1/2-\mu/(q+1)\ge3/8,
$$
where $a=\mathbb E[K-1_{\{K>0\}}]$. As a separate check, the intersection count in Theorem 13 cited below gives $\Pr_U(K=0)=q^{\binom d2}/G$.

With a uniform active label, $l\ge1$ informative observations have joint density $C^lK_l/N$ relative to independent unconditional masks, where $K_l$ counts common points. This integrates to one by $\mathbb E K_l=N/C^l$. On $K_l>0$ the posterior is uniform on the survivors. Write $h_l=\Pr(K_l>0)$ under the **unconditional** draws. The average conditional success is $C^lh_l/N$, including zero contribution from impossible sequences. In particular $e_2=a/\mu$. No averaging of $1/K_l$ under the unweighted mask law is justified. The uniform survivor rule attains the same error at every true label by the preceding transitivity. Average error bounds worst-case error below for any rule, even allowing extra private decisions. Always select the matching private label on its symbols, and complete the rule arbitrarily on impossible samples. This gives minimax equality without imposing a prior.

At $\rho=x/(n+x)$,
$$
 B_1/B_2=2n/((n-1)x),\qquad B_0/B_2=2n/((n-1)x^2),
 \qquad B_{l+2}/B_2\le 2x^l/(l+2)!.
$$
Conditional on truth and first mask the chance that any rival survives another $l+1$ draws is at most $(L-1)p^{l+1}$. For $xp\le1/2$ sum with $\sum_{l\ge1}z^l/(l+2)!\le z/3$ on $[0,1/2]$. The tail divided by $B_2$ is at most $2Lxp^2/3$. For $x=q$ this is at most $4/(3q)$, giving $R_D/B_2\le 4/q^2+4/q+2/q+4/(3q)<9/q$ and $R_U/B_2\ge3/16$. At $n=2$ the tail is empty. A uniform shared risk floor is $e^{-q}/2$ from the blanks. The overlap of a pair of active labels is at least $1-\rho$, even with padding. Private pairs need not overlap.

For the translated version the integer differences in the encoding have absolute value $<2N^3$ and the perturbation of $2N^2(j-k)$ has absolute value $<N^2$. Since $C\le L$ and $M\ge32L^6$, equality modulo $M$ forces equality of integer differences, then of $j-k$, then of $j+k$ for a nonzero difference. Hence unequal shifts leave at most one survivor. Each mask permits $L$ shifts containing a fixed label. The label likelihood for each of those shifts is $P(X)/L$ conditional on an informative observation. Summing the error over equal shifts cancels the uniform weight $1/M$, giving conditional risk $(N/C^l-h_l)/L^l$. Translation gives constant error. In particular the $l=2$ contribution is $w a$ for $w=B_2/L^2$. At $x=qL^2$ the first two contributions divided by $w$ are at most $4/(qL)^2+4/q$. For order $l+2$, bound $K_{l+2}-1_{\{K_{l+2}>0\}}$ by the surviving pair count. Its mean is $\binom L2(p/C)^{l+1}$. Since $p/C\le4q/L^2$, the total tail divided by $w$ is at most $16q^3/(3L)\le16/(3q)$. This gives $R_D\le13w/q$ and $R_U\ge3w/8$. Every label has the blank probability $n/(n+qL^2)\ge1/(1+M)$, giving the claimed shared pair and risk floors.

In both designs $2R_D<R_U$ already at $q=128$. The lower endpoint of U's allowed interval exceeds $R_D$. In F the ratio is at least $q/48$, excluding any fixed positive comparison factor by choosing a sufficiently large prime power, with the floor allowed to depend on that choice.


### Exact access and attempted counterexamples

Each call integrates a real function under the equal one-observation mean. The function can inspect up to $k<d$ normalized likelihood entries, including the public scaling factor from padding. Their joint law agrees for each index tuple by pattern matching. In the translated design condition first on the shift and pull back the selected labels to at most $k$ points. For product blocks each projection still uses at most $k$ points. A measurable within-call decision tree is allowed. For fixed observation and finite local state alphabet, decompose into finitely many paths of index and answer sequences and apply matching path by path. If integration uses a selected true law instead, its density is another inspected entry unless already selected. With $d-1$ other entries and that extra label one can test a basis and defeat the claim.

For pure density calls one fixed pair matches **all** such probes. For calls also using the raw observation the correct order is
$$
  \forall\ \text{deterministic procedures terminating on every allowed input},
  \quad\exists\ \text{two realizations giving the same transcript}.
$$
Take product Lebesgue probability on $[0,1]^I$ with the product sigma algebra and uncountable $I$. Require measurable sections in the observation for each possible fixed answer sequence, including the branch predicates. Simulate with an independent finite state. Each section uses only countably many coordinates by countable generation of the real Borel sets and closure of countably supported events under countable unions and complements. This describes dependence on coordinates, with no restriction on how the choice uses previous exact replies. A coordinate outside their union realizes the state by interval partition, including all shifts and private symbols. It gives exactly the simulated replies and a normalized likelihood vector. Its residual observations cannot improve the posterior bound.

**Termination detail.** Every finite prefix including its proposed next query can use such a fresh coordinate. An undefined integral there would contradict validity on actual inputs. If the simulation continued forever, one coordinate could avoid the countable union over the infinite trace and realize nontermination on an allowed input. This addresses the apparent circularity of choosing a coordinate only after termination. Countably many procedures per cell work identically. For a continuum of externally supplied rate parameters, take $|I|>|\mathbb R|$ and avoid the union over all those simulated traces too. Without such a union argument, the simultaneous statement concerns the same procedure on cells indexed by $(n,M)$.

A fixed pair of unequal laws is separated by some measurable event $A$ for a single label $i$, using the probe $1_A(x)f_i(x)$. Revealing the generator as a named atom also gives away its system. Thus an all-probe statement with raw observations is false. The proof supplies no lower bound against arbitrary full-vector probes, preprocessing that identifies the hidden partition, or integration returning whole functions indexed by arbitrary parameters.

### Amplification and both growth laws

For $b$ independent copies inside each observation use $N^b$ active tuples, padded to $M$. Conditional on an active label the blocks and times are independent, with a separate blank coin in each block. The uniform active prior factors. Both the posterior maximum and its expectation factor, the latter by independence under the uniform active prior. The product rule equalizes success. This gives $1-R=(1-r)^b$ for one-block risk $r$. A shared blank coin across the blocks would invalidate this argument. The active mean mass $N^b/M$ multiplies the block state probabilities, and active densities scale by $M/N^b$. The overlap floor for two tuples differing in one coordinate follows by integrating out common factors. The one-block blank gives $R\ge e^{-x}/2\ge2^{-2x-1}$.

For I18-P put $h=\log M$. The choices there give $\log N=\Theta(\sqrt h\log h)$ and $b=\Theta(\sqrt h/\log h)$. More generally for A14-P take $d$ the least odd integer at least $\max(5,k+1)$, $t=h/d$ and $q$ the first power of two at least $\max(128,t^2)$. Use $b=\lfloor h/\log N\rfloor$ and $x=\lceil\log b+(3/2)\log\log b\rceil$. Use the same arbitrary row in both arrays when $n=1$, $b<3$ or a needed size condition fails. Such cells can be infinite across the entire table. They occupy only a finite prefix on each fixed path. The arrays are specified before selecting the paths. Then $t\to\infty$, $\log N=\Theta(d\log t)$ and $b=\Theta(t/\log t)$ on every specified path. In both versions $x=O(1+\log h)$, $x^2/n\to0$ and $\sqrt{\log b}/q\to0$ on both grids. Therefore
$$
 B_0=\Theta(e^{-x}),\quad bB_2=\Theta(\sqrt{\log b}),\quad
 br_U\ge 3bB_2/16,\quad
 br_D\le bB_2(4/x^2+4/x+2/q+4xq^{3-d}/3).
$$
Here $xp\le1/2$ eventually. The last upper bound tends to zero, whereas $br_U\to\infty$. Use $R_D\le br_D$ and $1-R_U\le e^{-br_U}$. The shared lower risk bound and $x=o(n)$ force both error exponents to zero. Both one-block risks are $O(B_2)=o(1)$, so $-\log(1-R)=O(bB_2)=o(n)$. The amplification does not separate the exponents at growing arity.

For I18-E keep $q,d$ fixed, $x=q$, with common fallback rows for $M<N$. For each fixed $l$, $B_l\to e^{-q}q^l/l!$, and the tail mass above $m$ is at most $q/m$ by the mean. The one-block risks converge to the corresponding Poisson averages $r_\infty$, in $(0,1)$ by the blank term and uniform guessing. On the exponential grid the success exponent tends to
$$
 \frac{\gamma}{\log N}[-\log(1-r_\infty)].
$$
For $c=q^2e^{-q}/2$, $r_{\infty,D}\le9c/q$ and $r_{\infty,U}\ge3c/16$. In fact $2(9c/q)<3c/16$ and $(1-9c/q)^2>1-3c/16$. Thus even half the lower U exponent exceeds the full upper D exponent. This also separates the full mixture's liminf and limsup ranges via F1, without claiming either mixture limit exists. On the linear grid both success exponents vanish by guessing. On both grids $b\to\infty$ and $R\to1$ in both arrays, giving zero error exponents.

### Hidden permutation and the remaining uncertainty

Recover the collinearity graph on active labels by the pair events in H. A clique spans a totally singular space since $Q$ and every cross term vanish on its defining vectors. Every inclusion-maximal clique is a full generator by extension. **Greedily add vertices** adjacent to all previous choices in a single pass. This finds a generator $Y$ in $O(N^2)$ graph operations. Color any informative mask by the parity of $\dim(X\cap Y)$, read from $|X\cap Y|$. Pair zeros force every matched mask of size $L$ to be a generator. Use the state validation and public mass checks of H if the mask format is not promised. Ask for one color's probability and its joint probability with each point as in H. No graph isomorphism search is needed.

On the U trace an intersecting family containing positive mass from both colors has mass at most $2\mu/(q+1)<1/2$. Fix one positive member of each color. Each bounds the opposite color's mass in the family by $\mu/(q+1)$ since its expected intersection with a random mask is $\mu$. A single color has mass $1/2$ and is intersecting. For TV defined as the supremum of event discrepancies the lower bound $1/2$ follows by testing the family, and conditioning $P$ on one color attains it. This excludes a small perturbation of any relabeled intersecting law on the U trace.

To check H without assuming minimax symmetry of a matched $P$, put $s=1/2$ on the U trace, $0$ on D. The conditional color probabilities at each true point give opposite colors with probability $s$ on two draws. They imply conditional error at least $sq/(q+1)$ for the uniform survivor. With same colors, error requires at least $q^2+q$ other survivors. Their unconditional mean given truth and first mask is $(L-1)p$ by the pair probes. The resulting upper correction is at most $q/(q^2-1)<1.02/q$. The uniform-prior lower bound also gives $1-1/\mu$ at order two by $h_2\le1$. Put $a_0=B_0(1-1/N)+B_1(1-1/L)$. Then
$$
 y=a_0+B_2\max\{sq/(q+1),1-1/\mu\}\le R(P)
 \le a_0+B_2(s+1.02/q+4/(3q)).
$$
The right side is below $3/4$ by the binomial ratios. On U the second coefficient is at most $1.5sq/(q+1)$. On D, $(1-1/\mu)q\ge0.99$ and $qa_0/B_2\ge1.99$, giving $1.02+4/3<1.5(0.99)+0.5(1.99)$. Thus $R(P)\le1.5 y$ and $1-\sqrt{1-R(P)}\le2R(P)/3\le y$. Only the lower estimate uses the Bayes optimum. The upper estimate applies separately to every true label.

**Rigidity with all low-arity replies.** Suppose the direct mask model and all arities through $d-1$ agree with the reference. For each singular hyperplane within a generator, query all entries on a basis. Dividing the informative inclusion probability by the known active and informative factors gives $P(X)+P(Z)=2/G$ on its two extensions. The graph is connected and bipartite, so $P$ is constant on each color. Thus $P=\theta D_++(1-\theta)D_-$, with $\theta\in[0,1]$. Conversely every such mixture matches all the restricted density replies. The mass on a single generator measured by a basis recovers $\theta$. Testing every edge directly would take $GL/2$ probes, potentially superpolynomial in $M$ at maximal rank. This conclusion uses much more information than H. It may fail for partial low-arity transcripts.


## Impossibility and recovery

The promise U versus D requires distinguishing a basis probability. Choose $d$ labels forming a known generator basis for F. In S choose its encoded basis. Two distinct members already force shift zero by uniqueness of differences. Requiring all $d$ informative positive entries gives probabilities $\rho/(MG)$ and $2\rho/(MG)$ on S. For F the gap is $(N/M)\rho/G$. In the product model take tuples with that basis in block one and other coordinates fixed. Requiring the largest active density at all $d$ labels gives the gap $(N^b/M)\rho^b/(GC^{b-1})$ of I18. Requiring only **positive** entries gives the larger or equal gap
$$
 \Delta=(N^b/M)(\rho/G)(1-\rho+\rho/C)^{b-1}.
$$
The blank in the first block contributes equally. No private state has two positive entries. One call of arity $d$ suffices on each known pair. Unknown embeddings require further work such as H.

### Exact arithmetic on the geometric promise

Put $G_0=1$, $G_m=2\prod_{a=1}^{m-1}(q^a+1)$ for $m\ge1$, and
$$
 \beta_j=(-1)^{j+1}q^{\binom j2}{d\brack j}_q,\quad
 a_j=G_{d-j}/G\quad (1\le j<d),\quad
 a_d=\begin{cases}1/G&U,\\2/G&D.\end{cases}
$$
The Gaussian coefficient counts $j$-spaces in a $d$-space. Conditional on the first generator each of its $j$-spaces survives $l-1$ further independent masks with probability $a_j^{l-1}$. In an intersection of dimension $m$ the signed sum of nonzero subspaces with weights $(-1)^{j+1}q^{\binom j2}$ equals $1_{\{m>0\}}$. Indeed the generating polynomial including zero with opposite sign convention is $\prod_{i=0}^{m-1}(1-q^i z)$ by the Gaussian binomial recurrence, evaluated at $z=1$. Thus for $l\ge1$
$$
 h_l=\sum_{j=1}^d\beta_j a_j^{l-1}.
$$
In particular $h_{l,D}-h_{l,U}=q^{\binom d2}(2^{l-1}-1)/G^{l-1}$ for odd $d$. For the mixed law replace $a_d^{l-1}$ by $(2/G)^{l-1}(\theta^l+(1-\theta)^l)$ by conditioning on the first color. The same class-preserving action gives constant success.

Let $\Phi(v)=(1-\rho+\rho v)^n-B_0$ and $H(z)=\sum_j\beta_j\Phi(za_j)/a_j$. In the mixed case replace the last quotient by $(G/2)(\Phi(2z\theta/G)+\Phi(2z(1-\theta)/G))$, including at $\theta=0,1$. Summing the conditional formulas gives
$$
 1-r_{\rm direct}=(B_0+H(C))/N,\qquad
 R_{\rm translated}=B_0(1-1/M)+N\Phi(1/N)-H(1/L).
$$
For the padded product raise the first success to $b$. These formulas evaluate the promised examples without a product likelihood integral. They do not apply to arbitrary mask laws matched only on the H transcript. For those the common interval estimate still applies.

## Tightness and cost

Write $B$ for the full mixture including all weights, orders and both directions, and $T$ for X1's exact power score. The common sandwich implies $1-\sqrt{1-B}\le T\le 1-(1-B)^2$.

| Test | Benchmark and X1 | Verdict for restricted information |
| --- | --- | --- |
| Finite sample | Both satisfy $1-\sqrt{1-R}\le B,T\le R$. | F and S force incompatible intervals even with a shared scale. S gives a lower bound on every pair's overlap. |
| Lower and upper error exponents | Both preserve these for each grid. | Both limits are zero in P and E, for either grid and either array. No error exponent failure is shown. |
| Lower and upper success exponents | B can lose a factor of two on the exponential grid by I3. T preserves both. The linear exponents vanish. | E separates both exponential limits of R at fixed cap and even the permitted B ranges. Both linear limits are zero. Both limits in P vanish on both grids. |
| Reliable and strong sets | Both B and T preserve each set. | On both grids P has reliable set $(0,\infty)$ and strong set $\varnothing$ for D, reversed for U. E has strong set $(0,\infty)$ and reliable set $\varnothing$ for both. All boundaries relative to the rate domain are empty. |

For each fixed $0<\varepsilon<1$ the P arrays eventually give opposite answers for both $R\le\varepsilon$ and $R\ge1-\varepsilon$ at every rate on both grids. The admissible sets are cofinite for D's first and U's second tests, finite and possibly empty for the others. This says nothing universal about the first qualifying cell or monotonicity.

The obstruction grants free exact answers, unlimited optimization and memory, and any terminating number of calls under the arity restriction. It gives no computational lower bound for the general brief. The original $d=\Theta(\log M)$ in F,S at fixed $q$ becomes $\Theta_\gamma(n)$ or $\Theta_\gamma(\log n)$. In P the original $\Theta(\sqrt{\log M})$ becomes $\Theta_\gamma(\sqrt n)$ or $\Theta_\gamma(\sqrt{\log n})$. A14-P permits every sublogarithmic cap with the simultaneous quantifiers above. Shared dyadic risk floors cost $O(1)$ bits at fixed $q$ in F,E, $O(1+\log b)$ in P and $O(n\log M)$ in S. On the exponential grid these become constant, $O_\gamma(1+\log n)$ and $O_\gamma(n^2)$. On the linear grid they become constant, $O_\gamma(1+\log\log n)$ and $O_\gamma(n\log n)$.

For the following promise costs take the integer parameters, basis labels and design type as public, with the choice U or D hidden. A scalar oracle integrates an event. Its internal cost depends on the law representation. Use $h=\log M$, $b=1$ in a single block and $x=qL^2$ in S. The table gives coarse bounds covering F,S,P,E and A14-P on sufficiently large paths.

| Quantity | General $n,M$ | Exponential | Linear |
| --- | --- | --- | --- |
| Basis identification and formula | One call on $d$ labels, $O(d)$ powers, $O(d^2)$ Gaussian coefficient preparation, zero optimization dimensions | $O_\gamma(n)$ terms, $O_\gamma(n^2)$ preparation operations | $O_\gamma(\log n)$ terms, $O_\gamma((\log n)^2)$ preparation operations |
| Sufficient absolute precision bits for the event | $O(h+\log(n+1)+d^2\log q+bx/n)$ in direct blocks, omit $bx/n$ for S | $O_\gamma(n^2)$ | $O_\gamma((\log n)^2)$ |
| Exact arithmetic per promise, after the call | $O(d^2+d\log(n+1)+\log(b+1))$ integer operations on $O(D)$ bits, $D=h+bn(\log(n+x)+d^2\log q)$ | $O_\gamma(n^2)$ operations, $D=O_\gamma(n^3)$ | $O_\gamma((\log n)^2)$ operations, $D=O_\gamma(n(\log n)^2)$ |
| H with unknown permutation, exact oracle | $O(N^2)$ probes and graph operations, $O(N^2)$ graph bits, public validation scans may use $O(M)$ entries per query | $O_\gamma(e^{2\gamma n})$ probes | $O_\gamma(n^2)$ probes |

Absolute error below a quarter of the event gap suffices by thresholding. Use $1-\rho+\rho/C\ge(1+x/n)^{-1}$ for the direct estimate. For exact sums use common denominator $MN((n+x)NG)^n$ before powering by $b$. Division by $a_j$ cancels after subtracting $B_0$, since the difference of integer powers contains the difference of their bases. The signed coefficients and $G$ need $O(d^2\log q)$ bits. Exact subtraction prevents loss to cancellation. In direct U,D the smaller denominator $N((n+x)G)^n$ also works. Binary powering and ordinary integer operations give the table, with schoolbook bit work at most the operation count times $O(D^2)$ and $O((d^2+1)D)$ working bits if storing the coefficient table. For arbitrary real $\theta$ the identity is analytic, with no uniform bit guarantee here. Computing integer design parameters from transcendental ceiling tests is outside the public-parameter costs.

The enumeration in I18 is a valid looser alternative on the direct promise. The all-blank sequence has $N$ survivors and should be handled directly. Otherwise begin with an informative list to get $O(nL^2)$ comparisons per sequence. Enumerating $d$ by $2d$ matrices and filtering for reduced echelon form avoids duplicates. With a supplied field representation the elementary tests are polynomial in $d$ in field operations. The stated $\exp(O(nd^2\log q))$ work and grid substitutions follow from $\log G=O(d^2\log q)$. None of these estimates provides a bounded-arity general tensorisation.


## Primary comparisons

* [Pepe, Storme and Vanhove, Lemma 3, Theorem 13, `5 before Theorem 16 and Theorem 16](https://backoffice.biblio.ugent.be/download/1231350/1231354#page=10) give the counts, intersection enumeration, parity and odd-rank extremal result. The linked preprint uses pages 3, 10 and 12 for these passages. Theorem 16 concerns cardinality under counting measure. Applying it to a nonuniform matched $P$ would leave a gap, so the TV argument above uses point marginals instead.
* [Kiermaier, Schmidt and Wassermann, Lemma 5 and the discussion between Corollary 13 and Lemma 14](https://link.springer.com/article/10.1007/s10623-024-01491-x) identify these systems as Latin–Greek halvings and give the reduction in design strength. The agreement on all small-span inclusion events is an immediate consequence. The weighted rigidity statement follows by propagating edge sums, without requiring a uniform design hypothesis.
* [Rota, `5, pp. 351–352](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/rota1.pdf#page=12) derives the finite subspace Möbius coefficient and attributes it to Hall. A14-M applies that identity to the conditional mask law. For the rejected random square matrix route in I18, a fixed $j$-space lies in the kernel with probability $q^{-dj}$. With the Gaussian coefficient the absolute weighted term is $O(q^{-j(j+1)/2})$ since $\prod_{i=1}^\infty(1-q^{-i})>0$. This checks the stated reason that this route lacks a fixed high-order term.
* [Alekseev et al., Theorem 1, `2.1, Definition 5, Lemmas 6–8 and `2.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol339-ccc2025/html/LIPIcs.CCC.2025.29/LIPIcs.CCC.2025.29.html) treat almost independence and amplification by majority. Those statements do not imply equality of exact replies or the product rule for minimax success. The fresh-coordinate construction also appears in [I1.3](I1_obstruction_01.md).

The prior geometry and inversion are established results. Their combination with the testing constructions and oracle restrictions needs separate arguments. I make no priority claim for those combinations.

## Independent diagnostic computations

I18 relied on analytic estimates. The following independent diagnostics use exact integers and fractions. Run the Python block from the repository root with the shell block below. Python 3.14.10, exit 0. The first test uses $q=2,d=3$ **outside** the claimed inequalities to enumerate vectors, test all pairs and pointwise conditional success, verify distinct differences and check two blocks with private padding. The second derives a rank transition matrix independently from Theorem 13 with residual factor $G_{d-m}$ for current dimension $m$. For D, when $m=d$ retain even codimension with double weight. For smaller $m$ use matching of the entire local point set. This checks the power sum against direct binomial averaging and tests both finite estimates at the specified parameter values. The diagnostics do not certify any universal statement or asymptotic limit.

```sh
sed -n '/^```python$/,/^```$/p' research/attempts/A14_geometric_01.md | sed '1d;$d' | python3 -
```

```python
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

# Enumerate a small quadric from vectors. XOR is vector addition.
V = {a for a in range(1,64) if not ((a >> 3) & a).bit_count() % 2}
U = set()
for a,b,c in combinations(V,3):
    W = frozenset((a,b,c,a^b,b^c,a^c,a^b^c))
    if len(W) == 7 and W <= V:
        U.add(W)
Y = set()
for a in sorted(V,reverse=True):
    if all(a^b in V for b in Y):
        Y.add(a)
D = {W for W in U if len(W & Y) in (1,7)}
assert Y in U and (len(V),len(U),len(D)) == (35,30,15)
edges = set()
for i,j in combinations(V,2):
    Cij = frozenset(W for W in U if {i,j} <= W)
    assert len(Cij) == 2*len(Cij & D)
    if Cij:
        edges.add(Cij)
seen = {frozenset(Y)}
while True:
    bigger = seen.union(*(e for e in edges if e & seen))
    if bigger == seen:
        break
    seen = bigger
assert seen == U and len(edges) == 105
assert all((len(X & Z) in (1,7)) == ((X in D) == (Z in D))
           for X,Z in product(U, repeat=2))
M = 32*7**6
Z = [2*35**2*i+i*i for i in range(35)]
assert len({(a-b)%M for a in Z for b in Z if a!=b}) == 35*34
for A in (U,D):
    allp = []
    for l in range(1,4):
        h = F(sum(bool(set.intersection(set(V),*t))
                  for t in product(A,repeat=l)),len(A)**l)
        assert h == 7*F(1,5)**(l-1)-14*F(1,15)**(l-1)+8*F(1,len(A))**(l-1)
        for i in V:
            B = [W for W in A if i in W]
            s = sum(F(1,len(set.intersection(set(V),*t)))
                    for t in product(B,repeat=l))/len(B)**l
            assert s == 5**l*h/35
        allp.append(str(s))
    print(len(A),*allp)
# Combine two copies of the toy design, n=2, one private label.
p0, rho = F(1,2), F(1,2)
M, N = 35**2+1, 35
i,j,k = next((i,j,k) for i,j,k in combinations(Y,3) if i^j!=k)
for A in (U,D):
    active = [(V,p0)] + [(W,rho/len(A)) for W in A]
    gap = sum(p*r for X,p in active for Z,r in active
              if X!=V and Z!=V and {i,j,k}<=X and i in Z)
    assert gap*F(N*N,M) == F(N*N,M)*rho**2/(len(A)*5)
    law = [(V,p0)] + [(W,rho*5/len(A)) for W in A if i in W]
    pairs = [(len(X & Z),p*r) for X,p in law for Z,r in law]
    single = sum(p/a for a,p in pairs)
    b = sum(p*r/(a*c) for a,p in pairs for c,r in pairs)
    assert b == single**2
    print(len(A),gap*F(N*N,M),single,b)
from fractions import Fraction as F
from math import comb, prod

cases = 0
for q,d in ((128,5),(131,5),(256,7)):
    L,C = (q**d-1)//(q-1),q**(d-1)+1
    N,M = L*C,32*L**6
    g = [1]
    for j in range(d):
        g.append(g[-1]*(q**j+1))
    G = g[d]
    def gauss(m,i):
        return prod(q**(m-a)-1 for a in range(i))//prod(q**(a+1)-1 for a in range(i))
    for k in (1,2):  # U, D
        T = [[0]*(d+1) for _ in range(d+1)]
        for m in range(d+1):
            for i in range(m+1):
                f = 1 if m<d or k==1 else 2*(i%2==0)
                T[m][m-i] = f*gauss(m,i)*g[d-m]*q**(i*(d-m)+comb(i,2))
            assert sum(T[m]) == G
        v = [0]*d+[1]
        h = [0]
        for l in range(1,130):
            h.append(F(sum(v[1:]),sum(v)))
            v = [sum(a*b for a,b in zip(v,r)) for r in zip(*T)]
        for n in (2,3,17,129):
            for x in (q,q*L**2):
                B = [F(comb(n,l)*x**l*n**(n-l),(n+x)**n) for l in range(n+1)]
                def phi(t):
                    return ((n+x*t)/(n+x))**n-B[0]
                z = F(1,L) if x!=q else F(C)
                H = 0
                for j in range(1,d+1):
                    a = F(k if j==d else g[d-j],G)
                    H += (-1)**(j+1)*q**comb(j,2)*gauss(d,j)*phi(z*a)/a
                A = range(1,n+1)
                if x==q:
                    R = 1-(B[0]+H)/N
                    assert R == 1-(B[0]+sum(B[l]*C**l*h[l] for l in A))/N
                    assert (N*((n+x)*G)**n)%R.denominator == 0
                    assert R >= 3*B[2]/16 if k==1 else R <= 9*B[2]/q
                else:
                    R = B[0]*F(M-1,M)+N*phi(F(1,N))-H
                    assert R == B[0]*F(M-1,M)+sum(B[l]*(F(N,C**l)-h[l])/L**l for l in A)
                    w = B[2]/L**2
                    assert R >= 3*w/8 if k==1 else R <= 13*w/q
                cases += 1
print(cases,'exact checks')
```

Observed output

```text
30 1/7 11/21 17/21
15 1/7 5/7 19/21
30 49/29424 22/105 484/11025
15 49/14712 9/35 81/1225
48 exact checks
```

## Attempt history

| Date and source | Challenge | Outcome | First limitation |
| --- | --- | --- | --- |
| 2026-12-21, `3907994` | Test the exchange map in characteristic two, residue counts, padding, posterior bias and shift normalization. | G,F,S survive. | Common positive overlap for every pair requires S among these two designs. |
| Same | Try an event separating one raw density and simulate infinite adaptive traces. | Q survives per procedure with measurable sections. | One fixed pair for all raw probes fails. |
| Same | Share blank coins or let arity approach log size. | Independent coins are essential. A14-P extends to sublogarithmic caps. | The argument needs $b\to\infty$ and gives zero exponents there. |
| Same | Hide orientation by permutation or perturb the mask law. | Greedy recovery, sharp TV and weighted rigidity on the respective traces. | A diffuse mixture of embeddings need not have the same pair graph. |
| Same | Replace exhaustive product enumeration by subspace inversion. | Closed power sums and exact diagnostics above. | Uses the two-system model. General efficient evaluation remains open. |

## Formal verification and outcome

| Claim IDs | Exact Lean type | Revision, module and declaration | Command and versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I18-G,F,S,Q,P,E,H at `3907994` | Sketches only, no declarations | Pending | No Lean jobs run for this review | No axiom audit or kernel replay | A14 mathematical review only |
| A14-F,P,E,H,R,M | Sketches stated above | Pending | No Lean jobs run | Pending | Separate review required |

For formalization start with the finite unconditional survivor identity, then one-block estimates abstracted over a finite incidence structure. Keep transitivity, incidence counts and intersection parity as visible hypotheses until the actual hyperbolic quadric discharges them. Independently formalize the countable-coordinate realization, the block product in the frozen experiment and both path substitutions. Verify each resulting declaration using the [repository procedure](../../README.md#checking-a-proof). A conditional finite lemma alone cannot close the obstruction.

**Open.** The reviewed examples leave unrestricted polynomial scalar probes, error exponent obstructions and a growing-arity success exponent gap unresolved. The next distinct negative approach in [I18](I18_correlated_01.md) needs an embedding mixture whose independent cross-embedding intersections preserve the gap and whose pair statistics defeat graph recovery. A common hidden embedding reused across observations generally changes the conditional product law. On resumption use `3907994` for I18 and the [board](../BOARD.md) for current assignments.
