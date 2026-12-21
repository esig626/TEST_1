# I18. Correlated intersections with a shared scale

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [A11](A11_cost_02.md) · [L2](L2_lit_01.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I18_correlated_01 / I18 |
| Agent and date claimed | correlated, 2026-12-21 |
| Starting revision | f730798a2f03a66a4999d665420844f10bdb4db9235ec4f7db9cb8bd46cad609 |
| Claim published | `695be6d` |
| Exact question and method | Independently seek an incompatibility for coarse square-root comparison or success exponents with a shared positive scale. Review high-degree or geometrically correlated laws. |
| Dependencies and their verification status | I12 and L2-B motivating question. I16 and I17 coarse limitations reviewed. F1 and X1 as recorded on the board. All new assertions require independent audit and formal verification. |

## Claims

All new claims and calculations below are **sketches**. The scope of the obstruction is the number of labels used in an integrand. The question for polynomially many unrestricted scalar queries remains open.

Use a prime power $q\ge128$, odd $d\ge5$, $L=(q^d-1)/(q-1)$, $C=q^{d-1}+1$, $N=LC$, and $p=(q^{d-2}+1)^{-1}$. Work over $\mathbb F_q$. On the hyperbolic quadric of vector dimension $2d$, use all generators with uniform probability $U$, or the generators in one fixed system with uniform probability $D$. A generator is a maximal totally singular subspace. Its mask consists of its projective points. All dimensions below are vector dimensions.

| Claim ID | Exact statement with hypotheses as above | Label | Argument | Dependencies |
| --- | --- | --- | --- | --- |
| I18-G | For either law the presence indicators of every set of points of span dimension below d have the same joint distribution. For the intersection size K of two independent masks, the expected excess $a=\mathbb E[K-1_{K>0}]$ satisfies $a_D\le2/q$ and $a_U\ge3/8$. | sketch | Geometry below | Elementary linear algebra |
| I18-F | At every $n\ge2$ and $M\ge N$, the single-block direct experiment below has $R_D\le (9/q)B_2$ and $R_U\ge(3/16)B_2$ at $\rho=q/(n+q)$. Thus $2R_D<R_U$ for $q\ge128$, where R is the frozen minimax risk. | sketch | Conditional success and binomial bounds below | I18-G |
| I18-S | At $M\ge32L^6$ and $n\ge2$ the alternative translated design below with $\rho=qL^2/(n+qL^2)$ satisfies $R_D\le(13/q)B_2/L^2$ and $R_U\ge(3/8)B_2/L^2$. All pairs have overlap at least $1/(1+M)$. | sketch | Translation and the tail estimate below | I18-G, the difference construction of L2-S |
| I18-Q | Under the restricted access specified below, neither pair admits any common finite comparison answer. In the direct design a single d-coordinate probe distinguishes the alternatives. | sketch | Indicator matching and a fresh uniform coordinate | I18-F or I18-S |
| I18-P | There are two arrays indistinguishable by the same restricted probes of a growing arity that have opposite endpoint sets on both growth laws, simultaneously at every positive rate. | sketch | Direct product of independent blocks below | I18-G, I18-Q |

### Geometry and the two probability laws

Use $Q(x,y)=x\cdot y$ on $\mathbb F_q^d\oplus\mathbb F_q^d$ and its nondegenerate polar form $B(v,w)=Q(v+w)-Q(v)-Q(w)$. There are $N$ singular projective points, by counting the solutions with $x=0$ and with $x\ne0$, subtracting the zero vector and dividing by $q-1$. The totally singular subspaces have dimension at most d since each lies in its own orthogonal complement.

Every totally singular r-space can be carried to the first r coordinate axes in the x-space by an isometry. Indeed, to send a nonzero singular vector to $(e_1,0)$, first interchange x and y if needed, then apply $(A,A^{-T})$ for a suitable invertible A. Now $y_1=0$ and $y$ can be removed by $y\mapsto y+Sx$ for an alternating matrix S with the required first column. This works also in characteristic two. The other basis vectors have first y-coordinate zero by orthogonality. Subtract multiples of the first vector to remove their first x-coordinates and continue in the remaining coordinate pairs. Thus maximal spaces have dimension d and contain L points. Through a fixed singular r-space the generators are in bijection with those of the residual quadric of rank $d-r$, by taking the quotient of its orthogonal complement by that space.

Here is one way to derive the two systems. Join generators meeting in dimension $d-1$. Through such a common hyperplane H there are exactly two generators X and Y, since the residual rank-one form $xy$ has two singular points. For any generator Z put $j=\dim(Z\cap H)$. As $Z^\perp=Z$, the pairing between H and Z has rank $d-1-j$, so $\dim(Z\cap H^\perp)=j+1$. The nonzero line in the quotient selects exactly one of X and Y. Consequently the two dimensions of intersection with Z are j and $j+1$. Moreover, for $X\ne Z$ choose $z\in Z\setminus X$. Then $H=X\cap z^\perp$ is a hyperplane in X, and $H+\langle z\rangle$ is a neighbor with intersection dimension with Z increased by one. This proves connectedness and shows that the parity of $d-\dim(X\cap Z)$ gives the two classes relative to Z. In particular, any pair in the same class has odd intersection dimension. Every isometry preserves both classes or interchanges them. Swapping the x- and y-axes of the last coordinate pair interchanges them, as it takes the full x-space to a neighbor. Conjugating this swap by the preceding basis reduction gives a class exchange fixing any given totally singular r-space pointwise for $r<d$. The class-preserving group is therefore transitive on points, by composing a point map with a class exchange at its target when needed.

Both classes have equal size. Through any fixed collection of points spanning fewer than d dimensions they also have equal counts, including zero when the span is not totally singular. This proves matching of the all-present events and hence of every indicator pattern by inclusion-exclusion. A uniform generator includes a fixed point with probability $L/N=1/C$. For two distinct points in a common generator the joint probability is $p/C$ by the residual rank $d-1$ computation. The total number of generators is $G=2\prod_{j=1}^{d-1}(q^j+1)$ by the same recursion starting at rank one.

For independent masks from either law, $\mathbb E K=N/C^2=L/C=:\mu$ and $1\le\mu\le q/(q-1)\le2$. Under D, $K\ge1$, so $a_D=\mu-1\le2/q$. Under U the probability of opposite classes is $1/2$. In that case a nonempty intersection has dimension at least two and hence $K\ge q+1$. Therefore
$$
 a_U=\mu-1+\Pr_U[K=0]\ge\tfrac12-2/(q+1)\ge3/8.
$$
The bounds come from a correlated intersection law. In particular the binomial factorial moments used in L2-B do not hold here.

### Direct experiment and finite error

First let the labels be the N points. Independently at each of n draws, return a blank with probability $1-\rho$. Otherwise under point i return a generator from the chosen law conditioned to contain i. The one-observation mean has the blank probability above and the unconditional generator law on the informative part. Normalized likelihoods are 1 on a blank and $C1_{i\in X}$ on a generator X. The uniform prior gives a lower bound on the worst-case error of every randomized rule. Under this prior the posterior is uniform among surviving points. Selecting a uniform survivor, with an arbitrary normalized rule on an impossible observation, attains equal errors by the class-preserving group action. This proves minimax equality for the frozen unrestricted decision problem. Extra labels up to M can be appended with distinct private deterministic observations. Ignoring those labels on the old observations and selecting them on their own private observations preserves the risk by restriction and extension. On the old component all nonprivate density coordinates are multiplied by $M/N$ and private coordinates vanish.

Write $B_l=\binom nl\rho^l(1-\rho)^{n-l}$ and $e_l$ for the conditional error of the symmetric rule given l informative draws. Then $e_0=1-1/N$, $e_1=1-1/L$. At order two the joint law under a uniform label, relative to two unconditional generators, has density $C^2K/N=K/\mu$. Thus
$$
 e_2=a/\mu,\qquad e_{2,D}\le2/q,\qquad e_{2,U}\ge3/16 .
$$
For $l\ge3$, given the truth and the first informative generator, each other point in it survives each subsequent informative observation with probability p. A union bound gives $e_l\le (L-1)p^{l-1}$. This estimate needs no independence of the different rival points.

At $\rho=q/(n+q)$ the ratios $B_0/B_2\le4/q^2$, $B_1/B_2\le4/q$ and $B_{l+2}/B_2\le2q^l/(l+2)!$ for $1\le l\le n-2$ follow by cancellation. Since $qp\le1/2$,
$$
 \sum_{l=1}^{n-2}(B_{l+2}/B_2)e_{l+2}
 \le2Lp\sum_{l\ge1}(qp)^l/(l+2)!
 \le2Lqp^2/3\le 4/(3q).
$$
Here $L\le2q^{d-1}$ and $d\ge5$. Adding the terms gives I18-F. The common scale can be given by a maximal pair overlap of at least $1-\rho$ and a risk floor $(1-1/N)(1-\rho)^n$. With fixed q the latter is at least $e^{-q}/2$ uniformly in n since $(1+q/n)^n\le e^q$. Private padding does not provide a positive floor on **every** pair.

### Alternative with all pair overlaps positive

For I18-S use the encoding $j\mapsto2N^2j+j^2\pmod M$ of the N points numbered from 0, with $M\ge32L^6\ge4N^3$. Each integer difference has absolute value below $2N^3$, and the remainder $j^2-k^2$ has magnitude below $N^2$. Equality of two nonzero differences modulo M thus fixes the integer difference, then $j-k$ and $j+k$. For label $i\in\mathbb Z/M$, give probability $1-\rho$ to a blank and otherwise conditional mass $P(X)1_{i\in X+u}/L$ to generator X and shift u, where P is U or D and X here denotes its encoded set. The mean gives uniform shifts and law P, with informative densities $(M/L)1_{i\in X+u}$. Translation symmetry and uniform survivors give minimax equality as above. Unequal shifts yield at most one survivor. Summing over the M possibilities when all shifts coincide cancels the uniform label factor. With $K_l$ the size of the intersection of l independent unshifted masks,
$$
 R=B_0(1-1/M)+\sum_{l=1}^n B_l L^{-l}m_l,\qquad
 m_l=\mathbb E[K_l-1_{K_l>0}].
$$
We have $m_1=L-1$, $m_2=a$ and $m_{l+2}\le\binom L2(p/C)^{l+1}$ by counting pairs in the first mask. Since $p/C\le4q/L^2$,
$m_{l+2}\le2q(4q/L^2)^l$. Put $w=B_2/L^2$ and $\rho=qL^2/(n+qL^2)$. Dividing by w, the contributions of orders zero and one sum to at most $4/(qL)^2+4/q$. The sum above order two is at most
$$
4q\sum_{l\ge1}\frac{(4q^2/L)^l}{(l+2)!}
\le \frac{16q^3}{3L}\le\frac{16}{3q}.
$$
Indeed $4q^2/L\le1/2$. This yields the stated bounds and $2R_D<R_U$. The risk floor $(1-1/M)(1+M)^{-n}$ and all-pair overlap floor $(1+M)^{-1}$ are common to both laws.

### Access and exact indistinguishability

A restricted query may use any real integrable function of the normalized one-observation densities of at most $d-1$ selected labels. The labels may change adaptively between calls. All such joint distributions are identical by I18-G, including the public blank, shifts or private symbols when used. In the direct experiment a tuple of exactly d labels forming a basis of a generator from the retained class distinguishes the pair. The event that they all have the informative positive density occurs with probabilities $(N/M)\rho/G$ and $2(N/M)\rho/G$. This supplies recovery on the promised pair and proves the arity threshold on that pair only.

For queries depending also on the observation x, **do not** expose X as a named atom. The following realization quantifies over deterministic finite-query procedures. On the common space $[0,1]^I$ with product Lebesgue probability and uncountable I, realize the whole local state, including any private symbols and shifts, by partitioning one uniform coordinate in the proportions of the corresponding one-observation mean. Give each label the specified density as a function of this state. These densities integrate to one and average to one everywhere. The decision problem is unchanged because every likelihood depends only on the state, and on a sample the posterior and optimal symmetric rule use only the states.

Simulate the tree by integrating each allowed function of x and the selected coordinates with an independent state of the specified mean. For each possible density value the integrand is measurable in x and depends on at most countably many coordinates. Indeed the sets depending on countably many coordinates form a sigma algebra containing the cylinders, and it suffices to take preimages of a countable base for the real line. Use the product sigma algebra. After the finite transcript choose a coordinate outside all these countable sets and use it for both realizations. Independence makes every simulated answer exact. This is the fresh-coordinate device of [I1.3](I1_obstruction_01.md), applied to the whole finite local state. If the labels inspected can themselves be chosen sequentially within a call, the same proof works for a measurable decision tree reading at most $d-1$ entries on each branch, by taking the union over the finitely many possible branches for each call. A guarantee for arbitrary full-vector integrands would go beyond this argument.

No common output y can have $1-\sqrt{1-R}\le y\le R$ on both finite alternatives since $y\le R_D<R_U/2$. In particular no upper bound on the number of restricted queries is needed beyond finite termination in the observation-dependent model. With fixed $q=128$, taking the largest admissible odd d gives $d=\Theta(\log M)$ in either design. For every fixed $q\ge128$ the ratio in I18-F is at least $q/48$, so any fixed positive lower comparison factor can be excluded by first choosing q large enough. The scale may depend on this fixed q but is shared by the two alternatives.

### Growing number of blocks and both grids

For each sufficiently large cell put $h=\log M$, take q to be the first power of two at least $h^2$, d the largest odd integer at most $\sqrt h$, and $b=\lfloor h/\log N\rfloor$. These choices give $b=\Theta(\sqrt h/\log h)\to\infty$ and $N^b\le M$. Give the first $N^b$ labels the form $(i_1,\ldots,i_b)$ and use b independent copies of the direct experiment in each observation. Pad the other labels with private symbols as before. Use the same choice D or U in every block, and
$$
 x=\left\lceil\log b+\tfrac32\log\log b\right\rceil,
 \qquad \rho=x/(n+x).
$$
Set any common row in the finite range where the definitions or size conditions fail, and at $n=1$. These choices do not use $\gamma$. In each cell choose the fresh observation coordinate for the proposed deterministic procedure before following any paths. Countably many procedures can be matched per cell by the same argument as above if needed.

Uniform weights on the active labels give independent uniform label coordinates. Their posterior is uniform on a Cartesian product of survivor sets, and the product rule has constant success over those labels. Thus the entire minimax risk is exactly $1-(1-r)^b$ where r is the one-block risk at this n and rate. Under the active part of the one-observation mean, a label density is its product of b block densities multiplied by $M/N^b$. The vector on any $d-1$ labels is determined by at most $d-1$ points per block, so the matching still holds. A pair of active labels differing in one coordinate has overlap at least $1-\rho$. The risk is at least $B_0(1-1/N)$ from just one block. In particular $e^{-x}/2$ is a common floor, with a public dyadic floor $2^{-2x-1}$.

On either ceiling grid $x^2/n\to0$, so $B_0=(1+x/n)^{-n}=\Theta(e^{-x})$ and $B_2=\frac{n-1}{2n}x^2 B_0$. We have $x\sim\log b$, hence $bB_2=\Theta(\sqrt{\log b})$. The preceding binomial calculation with x in place of q gives
$$
 r_U\ge(3/16) B_2,
 \qquad
 r_D\le B_2\left(4/x^2+4/x+2/q+2Lxp^2/3\right).
$$
Here $xp\le1/2$ eventually and $Lxp^2\le2xq^{3-d}$. Therefore $br_D\to0$ while $br_U\to\infty$, implying $R_D\to0$ and $R_U\to1$ by $R_D\le br_D$ and $1-R_U\le e^{-br_U}$. Both endpoint sets are incompatible for every positive rate on both growth laws. At any fixed $0<\varepsilon<1$ the two alternatives also give opposite answers eventually for each of the two sample-size tests in the brief.

Neither exponent needs to differ in this example. The risk floor above and $x=o(n)$ give both error exponents zero for both arrays. For success, $B_0+B_1=O(B_2)$ and the same upper tail estimate with $e_2\le1$ yields $r_U,r_D=O(B_2)=o(1)$. Consequently $-\log(1-R)=O(bB_2)=o(n)$ on both paths. Both lower and upper success exponents vanish.

### Separate fixed-arity exponent examples

| Claim ID | Exact statement with hypotheses above | Label | Argument | Dependencies |
| --- | --- | --- | --- | --- |
| I18-E | For each fixed odd d and fixed $q\ge128$, the b-block construction with $b=\lfloor\log M/\log N\rfloor$ and $\rho=q/(n+q)$ has disjoint ranges for the two success exponents in the exponential regime. | sketch | Bounds below | I18-F |

Use the same block construction and padding. In this case $B_2\to c=q^2e^{-q}/2>0$, and $b/n\to\gamma/\log N$ on the exponential grid. The upper success exponent for D is at most
$$
 \frac{\gamma}{\log N}\big[-\log(1-9c/q)\big],
$$
strictly below the lower success exponent for U, at least $(\gamma/\log N)[-\log(1-3c/16)]$. Both upper and lower limits are thus separated. On either grid the one-block all-blank event gives a positive constant lower bound for r, so $R\to1$ and both error exponents vanish. On the linear grid both success exponents vanish by uniform guessing. This fixed-arity obstruction does not establish an exponent gap at growing arity.

## Tightness and cost

Write B for the frozen fully optimized mixture and T for the exact power score at $M+2$ with the equal one-observation mean. Nothing in this record changes the benchmark. [F1](F1_formal_01.md) and [X1](X1_coord_01.md) imply $1-\sqrt{1-B}\le T\le1-(1-B)^2$ via the common comparison with R.

| Test | Full B compared with R | Exact T and restricted-observation obstruction |
| --- | --- | --- |
| Finite sample accuracy | F1 gives $1-\sqrt{1-R}\le B\le R$. | X1 gives the same guarantee. I18-F,Q preclude any common answer under the arity cap. I18-S also permits a shared all-pair overlap floor. |
| Error exponent | Both limits equal those for R on both grids. | X1 preserves both limits. In I18-P,E both are zero on both paths. No error-exponent obstruction follows here. |
| Success exponent | A factor of two is possible on the exponential grid by I3. Both linear limits vanish. | X1 preserves both limits. I18-E excludes fixed arity for either success-exponent limit on the exponential grid. I18-P has zero lower and upper limits on both grids. |
| Zero and one endpoint sets | F1 preserves both sets on both grids. | X1 likewise. I18-P has reliable set all positive rates and strong set empty for D, with the sets exchanged for U. Both boundaries relative to $(0,\infty)$ are empty. |

No computation, integration precision, memory or search charge applies in this obstruction. It concerns insufficient information even with exact replies. The arity is a per-call restriction. The number of integrals alone does not bound that arity.

| Resource | General n and M | Exponential grid | Linear grid |
| --- | --- | --- | --- |
| Arity below which finite comparison of I18-F fails with fixed q | $d=\Theta(\log M)$ | $\Theta_\gamma(n)$ | $\Theta_\gamma(\log n)$ |
| Arity threshold lower bound for I18-P | $d=\Theta(\sqrt{\log M})$ | $\Theta_\gamma(\sqrt n)$ | $\Theta_\gamma(\sqrt{\log n})$ |
| Shared positive risk-scale bits | $O(1)$ in I18-F at fixed q and I18-E. $O(1+\log b)$ in I18-P. $O(n\log M)$ in I18-S | Respectively $O(1)$, $O_\gamma(\log n)$, $O_\gamma(n^2)$ | $O(1)$, $O_\gamma(1+\log\log n)$, $O_\gamma(n\log n)$ |
| Parameters, constraints and preparation | No restriction apart from the density coordinates per probe. Uniform active weights suffice by symmetry. Direct active states number at most $(G+1)^b$ per observation. | $\log((G+1)^b)=O_\gamma(n^{3/2})$ for I18-P | $O_\gamma((\log n)^{3/2})$ for I18-P |
| Work, precision and memory | Arbitrarily many finite adaptive calls of the stated arity, exact real values, unlimited other resources | Same | Same |

In I18-F one recovery probe requires only a comparison of a d-coordinate event with a threshold. The gap $(N/M)\rho/G$ needs $O(\log M+\log(n+1)+d^2\log q)$ absolute precision bits at the chosen rate. This is $O_\gamma(n^2)$ on the exponential and $O_\gamma((\log n)^2)$ on the linear grid at fixed q and the maximal d. For I18-P,E choose d labels with the first coordinates forming a generator basis and all other coordinates fixed. The maximum positive density $MC^b/N^b$ on all d labels forces all blocks informative. The gap in its probability is $(N^b/M)\rho^b/(GC^{b-1})$. The corresponding bit count is $O(\log M+b\log(n+1)+d^2\log q)$, at most $O_\gamma(n\log n)$ and $O_\gamma((\log n)^2)$ respectively. Distinct private symbols cannot cause d positive coordinates. These are information recovery statements on the promised pairs. They do not give a general algorithm. The explicit upper and lower bounds already determine which endpoint alternative occurs. For exhaustive numerical recovery on this finite promise one may sum over the at most $(G+1)^n$ one-block state sequences using survivor counts, with $O(nL^2)$ elementary point comparisons per sequence for direct sorted or unsorted lists, and then exponentiate the one-block success to b. Generators can be obtained by enumerating at most $q^{2d^2}$ matrices in reduced row echelon form and testing rank, singularity and parity by polynomial field work in d. The enumeration takes $\exp(O(n d^2\log q))$ arithmetic operations up to polynomial factors, namely $\exp(O_\gamma(n^2))$ and $\exp(O_\gamma(n\log n))$ under I18-P. For the direct single-block fixed-q maximal-d design these upper bounds become $\exp(O_\gamma(n^3))$ and $\exp(O_\gamma(n(\log n)^2))$. At these rational rates common denominators for one-block average success divide $N((n+x)G)^n$ with x the chosen integer rate numerator, also taking $x=q$ when applicable. Streaming needs polynomial bit storage in n, M and the displayed denominator length, and raising to b increases the bit counts by at most a factor b. This enumeration is only a sufficiency argument for recovery on the witness. It does not satisfy the ban on product evaluations for a proposed tensorisation.

## Impossibility and recovery

### Challenge to hiding the system by a random relabeling

| Claim ID | Exact statement with hypotheses of I18-F | Label | Argument | Dependencies |
| --- | --- | --- | --- | --- |
| I18-H | In the direct single-block design, use any permutation of the N active point labels. Against either permuted reference transcript, $O(N^2)$ unrestricted scalar probes suffice for a common finite comparison on all matched mask laws. Against the U transcript no matched probability on masks can be within TV distance $1/2-2/(q+1)$ of a law supported on a pairwise intersecting family, except possibly at equality. | sketch | Graph recovery and conditional error bounds below | I18-G,F |

Keep the direct design and the public padding. Allow the law P of the informative masks of size L to vary, with equal point marginals $1/C$, without assuming transitivity for P. The information hidden by the restricted probes is whether two generators come from opposite systems. This bit is exposed by the entire local likelihood vector in a known geometry. Even a hidden permutation of the labels leaves an observable graph.

On the reference transcript ask for the probability that points i and j both have the informative positive density for each pair of active labels, dividing by the known active and informative probability. The answer for distinct points is $p/C$ for collinear pairs and zero otherwise. Thus one obtains the collinearity graph. Every clique spans a totally singular space, by the formula for Q on linear combinations. The L-cliques are exactly generators. Recover their two systems by parity of the dimension of intersections, which can also be read from the cardinalities. Alternatively take any graph isomorphism to the known geometry by unrestricted search. A graph automorphism preserves the two systems or exchanges them because it preserves all generator intersections. This is a bound on the number of probes only.

Any matched P must put all mass on generators in this graph by the zero entries. Ask also for the probability of one of the systems and the joint probability that i lies in the drawn generator of that system, for each active i. Given an informative draw these probabilities are divided by the same known active and informative factors. Under the U transcript the system has probability $1/2$ even conditional on any point i. Under the D transcript it is constant zero or one. These answers can be obtained by functions of the normalized density vector alone. To enforce that there are only states of the specified form one may also ask for the integral of the indicator of invalid vectors and the probabilities of the prescribed public components, so an arbitrary perturbation cannot exploit off-design observations on a matched trace.

On the U trace any pairwise intersecting family of L-sets can contain P-mass at most $1/2+2/(q+1)$. Indeed, if it contains a positive-mass generator X, every other generator Y in the family from the opposite system must meet X in at least $q+1$ points. The unconditional expectation of $|X\cap Y|$ for fixed X is $L/C\le2$. The other system thus contributes at most $2/(q+1)$, and X's own system at most $1/2$. This proves the TV claim even for a different hidden permutation. In particular, the small positive correction in [L2-H](L2_lit_01.md) cannot convert a relabeled D into a mask law matching this U transcript.

There is also a common estimate for **every** matched P. Write $s=1/2$ on the U trace and $s=0$ on the D trace. The probability of opposite systems for two independent informative draws is s, also conditional on a fixed true point for two draws from its conditional law. For such draws, given the truth i and the first generator, each of the other $L-1$ points of that generator survives the second draw with probability p from the pair probes. Intersections from opposite systems have at least $q+1$ points. Same-system intersections of size above one have at least $q^2+q+1$ points. The conditional error of a rule choosing uniformly among survivors at two informative draws is thus bounded above by
$$
 s+\frac{(L-1)p}{q^2+q}\le s+\frac{1.02}{q}.
$$
For the last inequality use $L-1=q(q^{d-1}-1)/(q-1)$ and $p\le q^{2-d}$. The uniform-prior error at order two is at least $s q/(q+1)$, and is also at least $1-1/\mu$ by the size-biased calculation for arbitrary P. For zero and one informative draws the symmetric rule has constant error. At higher orders the same conditional tail argument as I18-F uses only pairs. Comparing the uniform-prior lower bound with the maximum error of that rule gives
$$
 y:=B_0(1-1/N)+B_1(1-1/L)+B_2\max\{sq/(q+1),1-1/\mu\}
 \ \le R(P)\le
 B_0(1-1/N)+B_1(1-1/L)+B_2(s+1.02/q+4/(3q)).
$$
The right side is below $3/4$ using $B_2\le1$ and the two ratio bounds. For $s=1/2$ the coefficient $s+1.02/q+4/(3q)$ is at most $1.5 s q/(q+1)$. For $s=0$, $1-1/\mu=(q^{d-1}-q)/(q^d-1)\ge0.99/q$ and $B_1(1-1/L)/B_2\ge1.99/q$. Hence the upper bound is at most $1.5 y$ also in this case. Consequently $y\ge2R(P)/3\ge1-\sqrt{1-R(P)}$. No use of a uniform minimax optimizer for nonsymmetric P is made.

These probes distinguish the two systems as needed in the reference model. They do not give an efficient general procedure. The graph search can take $N!$ permutations, the elementary graph table takes $O(N^2)$ space, and at most $O(N^2)$ single-observation calls suffice with free exact arithmetic. For fixed q and maximal d this is $O_\gamma(e^{2\gamma n})$ or $O_\gamma(n^2)$ under the two grids. No stability to noisy replies is asserted. The obstruction to the relabeling strategy concerns traces on a **single** permuted geometry. A broad mixture of embeddings has no such zero pattern in general.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `695be6d` | Review the factorial moments and the common-answer challenge in L2-B and A11. Consider repeated independent copies of the small agreement gap. | Replication can enlarge ratios at fixed arity. | Replicating labels also raises any allowed polynomial budget, while the known gap shrinks with that budget. | No unrestricted lower bound follows. |
| Same | Compare approximate inclusion-exclusion, narrow Boolean certificates and the address counterexample below. | General bounds do allow a large gap on correlated events. | They do not realize a pair of independent draws from the same hidden mask law with a matching adaptive trace. | Seek a geometry with explicit correlations and symmetry. |
| Same | Use ordinary random square matrices and kernel point masks. | The mean number of j-subspaces in a uniform square matrix kernel is $[{d\atop j}]_q q^{-dj}$. | Even the alternating inversion weight $q^{j(j-1)/2}$ leaves a rapidly decreasing product. This gives no fixed gap as j grows. | Singular spaces on a hyperbolic quadric avoid the same calculation. |
| Same | Use the two systems of generators and a translated embedding, then the simpler direct experiment. | I18-G,F,S,Q give incompatible coarse intervals with a common scale for growing arity. | One extra coordinate suffices on the direct pair. | The scope is sharper than fixed arity for this finite question. |
| Same | Give labels independent coordinates and vary the number of blank observations. | I18-P separates both endpoint sets. I18-E separates exponential success exponents at fixed arity. | The growing-arity example has no exponent gap. | Both designs use the same two one-block laws. |
| Same | Randomize the embedding by permuting all labels and allow positive correction. | I18-H gives a common coarse estimate on the reference traces. | The graph and orientation probabilities are available from polynomially many unrestricted probes. | Likelihood probes may exploit the entire vector. |

## Independent audit and primary comparisons

An independent auditor is needed. Please challenge the system exchange at small spans, the size bias in the conditional error, the realization with arbitrary observation-dependent probes, and the transfer to b blocks. No numerical evidence is used.

* [Pepe, Storme and Vanhove, Lemma 3, Theorem 13 and p. 1298 immediately before Theorem 16](https://biblio.ugent.be/publication/1231350/file/1231354.pdf#page=8) give the generator counts, intersection enumeration and the two systems with the parity property. Their Theorem 16 characterizes maximum intersecting families at odd rank. The calculations here use the elementary parity argument above. The statistical experiment, adaptive scope and error bounds require additional steps.
* [Alekseev et al., Theorem 1, §2.1, Definition 5 and Lemmas 6–8](https://eccc.weizmann.ac.il/report/2025/058/download/#page=4) distinguish an almost independent distribution by a Boolean formula in disjunctive normal form. Their address construction does not give equality of exact scalar transcripts or a difference of two i.i.d. observation laws of the required form.
* The coordinate construction follows [I1.3](I1_obstruction_01.md). The graph probe challenge is separate from the degree-dependent relative failure of [I17](I17_mask_03.md) and the absolute failure of [I16](I16_agree_05.md). No priority claim is made.

## Formal verification

| Claim IDs | Exact Lean type | Revision, module and declaration | Command and versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I18-G,F,S,Q,P,E,H | No Lean declarations yet. Quantifiers are the sketch statements above. | Pending | Lean per [environment](../ENVIRONMENT.md), no jobs run | Pending | Pending |

For formalization start with the direct single-block finite result. A finite incidence lemma needs equal mask sizes and point probabilities, the given conditional pair probabilities, a transitive group on points, same-system intersections nonempty and opposite-system intersections either empty or of size at least $q+1$. The validity of those hypotheses for actual quadrics must be proved separately before any resulting obstruction is unconditional. The finite estimates alone do not establish the measurable fresh-coordinate transcript argument or either path result.

## Outcome

The sketches exclude bounded label arity with a shared scale, including growing arity in I18-F and I18-P. The hidden-embedding test I18-H leaves the unrestricted problem open. The next distinct question is whether a mixture of many geometries can spread its pair incidences while preserving an intersection gap **between independent draws from that mixture**. A proposed mechanism must control cross-geometry pairs, since concentration of the hidden law on a single geometry permits graph recovery. See the [board](../BOARD.md) for coordination, audit and further attempts.
