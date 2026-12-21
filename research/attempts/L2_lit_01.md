# Attempt record

[Shared board](../BOARD.md) · [Brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | L2_lit_01, L2 |
| Agent and date claimed | lit (evaluation_review), 2026-12-21 |
| Starting revision | `2c59026abdf48ffa9f4e25057970fcfa4f5f85b48d460e7bad82024af7020150` |
| Exact question and method | Independently investigate deterministic polynomial evaluation of the optimized power deficit with an explicit precision scale, from normalized one-observation integral queries. Compare product-distribution approximation and counting methods with oracle lower bounds. |
| Dependencies and their verification status | F1 and X1 as recorded. T2, I1, A3, A4 and I4–7 as prior attempts only. New mathematical claims require separate audit and formal verification. |

## Claims

Claim published in `6b152fa`. Every new mathematical assertion in this record is a **sketch**. No certification, priority or final impossibility claim is made.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| L2-H | On a finite set with full-support reference U, a family with second-moment discrepancy δ as below can be perturbed by at most η + 2k√(δ/η) in total variation to match any k-dimensional space of U-expectations containing constants, for at least one family member. | sketch | Sensitivity, truncation and positive correction below | Finite-dimensional norm duality |
| L2-C | For all sufficiently large powers of two q and t = ⌊√log q⌋, permuted polynomial evaluation words have δ ≤ 2q^(−t). Two independent such words disagree everywhere with probability different from uniform by at least 1/(4t!). | sketch | Orthogonal products and alternating sums below | Finite field interpolation |
| L2-S | For each n ≥ 2 and sufficiently large M, a legal row with input law π gives the displayed scalar linear queries and the exact optimized power deficit through set intersections, including zero coordinates and the entire simplex. | sketch | Cyclic translation and distinct differences below | F1 for the parallel risk calculation only |
| L2-D | For every n ≥ 2 and sufficiently large M, every deterministic algorithm with at most q^(t/4)−1 exact adaptive normalized scalar queries fails to estimate the row's optimized power deficit to absolute error 1/(4M) on some input. Here q is the largest power of two ≤ M^(1/8), and the overlap scale b=1 suffices. The same impossibility holds for estimating the actual risk at this accuracy. | sketch | Matched adaptive transcripts below | L2-H, C, S |

The target in L2-D is the exact score $T=1-\inf_w\int\|(w_i f_i^{(n)})_i\|_p\,d\mu^n$ from [X1](X1_coord_01.md), $p=M+2$, or separately the frozen risk $E=e_n^\star$. This product expression identifies the estimand for a lower bound. It is never offered as a numerical procedure. The estimate $|\widehat T-T|\le1/(4M)$ is weaker than $0\le T-y\le E/(4M)$ for the given row, as used in [P1](P1_coord_01.md). In particular no algorithm with that budget can always supply this latter certificate on the actual input. The four tests allow other estimates and other certificates.

### Access, quantifiers and scope

For each legal cell $(n,M)$ the only law access is a real scalar integral
$$\int \phi(x,(dR_i/d\mu(x))_i)\,d\mu(x),\qquad \mu=M^{-1}\sum_i R_i.$$
The integrand can be any real-valued function of the displayed local data, public information and earlier replies. The witness is finite. Real computations, arbitrary adaptive choices and memory are free. This admits expectations under each label by multiplying by its density, all bounded probes and every finite parameter list one scalar at a time. Complex values count twice. We may supply the flag for nonzero risk, the promise $\max_{i\ne j}\int\min(f_i,f_j)d\mu\ge2^{-1}$ and the public witness encoding. No independent access to the hidden probabilities, conditional sampler, full function-valued answer or reference disclosing raw atom masses is assumed. Exact answers also defeat any rule required to work for all positive additive tolerances with arbitrary admissible replies, by simulating a fixed legal reply function of the exact value. A randomized success probability is outside this negative claim.

A family is indexed freely by cells before paths are evaluated. For a given deterministic row algorithm take one public base array and a second array constructed separately in every sufficiently large cell from the corresponding base transcript. They are then fixed for every $\gamma>0$ and both ceiling laws. The statement is a worst-case row cost bound. No assertion about access to additional joint information linking rows is needed.

### L2-H. Turning a small variance into exact answers

Let $U$ be a probability positive on every point of a finite space $\Omega$, and let $D_\theta$ be random probability measures on it such that every real function $f$ satisfies
$$\mathbb E_\theta[(D_\theta f-Uf)^2]\le\delta U(f^2).$$
Here $Pf$ denotes expectation. Fix any $k$-dimensional real space $H$ of functions containing constants, and $0<\eta<1$. Choose a basis $h_1,\ldots,h_k$ maximizing absolute determinant among vectors in the $L^1(U)$ unit ball in any fixed coordinates. Compactness and a positive feasible determinant justify this. By replacing the $j$th vector, every $h=\sum_j a_j h_j$ has $|a_j|\le U|h|$. Thus $s(x)=\sum_j|h_j(x)|$ satisfies $Us\le k$ and $|h(x)|\le s(x) U|h|$.

Take $A=\{s\le k/\eta\}$, so $U(A^c)\le\eta$. In the space $H1_A$ choose an $L^2(U)$ orthonormal basis $v_1,\ldots,v_r$, $r\le k$. For at least one $D=D_\theta$ we have $\sum_j(Dv_j-Uv_j)^2\le k\delta$ by averaging. This includes the zero-dimensional case. For this same $D$ and all $h\in H$, Cauchy–Schwarz gives
$$|r(h)|=|(D-U)(h1_A)|\le\sqrt{k\delta}\,\|h1_A\|_2\le k\sqrt{\delta/\eta}\, U|h|=c\,U|h|,$$
where the second inequality uses $U(h^2 1_A)\le (k/\eta)(U|h|)^2$. Extend $r$ from $H$ to $L^1(U)$ with norm at most $c$ by Hahn–Banach, so $r(h)=U(gh)$ for some $|g|\le c$. Equivalently the vector of discrepancies on the basis lies in the image of the box $[-c,c]^\Omega$ under $g\mapsto(U(gh_j))_j$. A separating functional outside that compact convex image would give $r(h)>cU|h|$ for some linear combination $h$.

Write $D|_A$ for unnormalized restriction. The measure
$$P=\big[D|_A+U|_{A^c}+(c-g)U\big]/(1+c)$$
is nonnegative and $Ph=Uh$ for all $h\in H$, including $h=1$. Also $D(A^c)\le\eta+c$ by that constant's discrepancy. Since $P$ and $D$ both dominate $D|_A/(1+c)$,
$$\operatorname{TV}(P,D)\le1-D(A)/(1+c)\le\eta+2c.$$
This exact correction is important. Small variance of the unperturbed family by itself cannot defeat arbitrarily precise adaptive integral queries.

### L2-C. A family on words

Let $q$ tend to infinity through powers of two, $t=\lfloor\sqrt{\log q}\rfloor$, $\Omega=\mathbb F_q^{\mathbb F_q}$ and $U$ the uniform word law. Sample a polynomial over $\mathbb F_q$ of degree $<t$ by choosing its $t$ coefficients independently and uniformly and evaluate at every field element. Denote this random word by $W$. Distinct positions in any set of size at most $t$ are independent uniform symbols by interpolation. Two independent words agree at all positions with probability $q^{-t}$ and at most $t-1$ positions otherwise by the root bound. For each position $i$, independently choose a uniform permutation $\theta_i$ of the alphabet. For fixed $\theta$, let $D_\theta$ be the law of $(\theta_i(W_i))_i$. The same permutations apply to both independent words drawn from that law.

**Variance bound.** Fix an orthonormal basis for functions on a uniform symbol with the first element constant one and all others centered. Tensor products give an orthonormal basis on words. For centered basis functions $b,d$ the permutation average of $b(\theta_i(u))d(\theta_i(v))$ equals their inner product times $1$ for $u=v$ and $-1/(q-1)$ otherwise. This follows by summing the product over all unequal ordered symbols. A constant paired with one centered function gives zero. Hence different tensor basis functions have zero cross moment under $\theta$ when evaluating their $D_\theta$-means. The constant has zero discrepancy. For a nonconstant basis function supported on $S$, $\ell=|S|$, the second moment is
$$\mathbb E_{W,W'}\prod_{i\in S}\frac{q1_{W_i=W'_i}-1}{q-1}.$$
For $\ell\le t$ it vanishes by independence. For $\ell>t$ bound its magnitude by the contribution $q^{-t}$ of identical words plus
$$\sum_{j=0}^{t-1}\binom{\ell}j q^{-j}(q-1)^{-(\ell-j)}
\le (2/(q-1))^\ell.$$
Indeed agreement on a specified $j$-set has probability $q^{-j}$, and distinct words agree on at most $t-1$ positions. For large $q$, $(2/(q-1))^{t+1}\le q^{-t}$ since $t=o(\log q)$. Parseval gives L2-H with $\delta=2q^{-t}$ for arbitrary real functions.

**A detectable two-word event.** For independent words from any one law let $K$ count agreeing positions. Under either $U$ or $D_\theta$,
$$\mathbb E\binom Kj=a_j=\binom qj q^{-j}\quad (0\le j\le t).$$
Under $U$, $\Pr[K=0]=\sum_{j=0}^q(-1)^j a_j$. Under $D_\theta$ it is
$$\sum_{j=0}^{t-1}(-1)^j a_j-(-1)^{t-1}q^{-t}\binom{q-1}{t-1}.$$
This uses the alternating binomial identity at $K=q$ and the complete sum for all other possible $K$. The magnitude of the uniform remainder is at least $a_t-a_{t+1}$, while the extra term has magnitude $(t/q)a_t$. Their difference in magnitude is at least
$$a_t(1-1/(t+1)-t/q)\ge1/(4t!)$$
eventually, since $a_t=t!^{-1}\prod_{j<t}(1-j/q)$ and $t^2/q\to0$. No cancellation estimate relies on a choice of permutations.

### L2-S. Exact embedding as a legal experiment

Fix $n\ge2$, and let $q$ be the largest power of two with $q^8\le M$. Label hypotheses by $G=\mathbb Z/M\mathbb Z$. Assign each position-symbol pair a different index $0\le j<d=q^2$ and encode that pair by $a_j=2d^2 j+j^2\pmod M$. All ordered nonzero differences $a_j-a_k$ are distinct. Indeed each integer difference has magnitude below $2d^3$, so modular equality is integer equality for large $q$. The residual $j^2-k^2$ lies strictly between $-d^2$ and $d^2$, fixing $j-k$ from equality of differences. Since $j-k\ne0$, equality also fixes $j+k$. Write $A_x$ for the set of the $q$ encodings in word $x$. Its intersection with $A_y$ has size $K(x,y)$.

For any probability $\pi$ on words and $\rho=1/(nq)$ define the one-observation law under label $i$ by a blank symbol with probability $1-\rho$ and otherwise output $(x,u)\in\Omega\times G$ with conditional mass
$$\pi(x)1_{i\in A_x+u}/q.$$
This sums to one since there are $q$ admissible translations. The common uniform mixture has blank mass $1-\rho$, nonblank mass $\rho\pi(x)/M$ at $(x,u)$ and densities respectively $1$ and $(M/q)1_{i\in A_x+u}$. The chosen density values at zero mass never affect a query. Each permitted scalar is a constant plus a linear functional of $\pi$. Every pair has overlap at least $1-\rho\ge1/2$. The blank-only event gives $E\ge(1-\rho)^n(1-1/M)\ge(1-1/q)(1-1/M)$ by uniform averaging. Thus scale information can be fixed before choosing $\pi$.

Cyclic translation of $i$ and $u$ preserves the experiments. Averaging any weight over this group gives the uniform simplex point. Convexity of each integrated norm, including the maximum norm, makes this point a minimizer over the full simplex. Put $a=1/(M+2)$ for the power formula. For the parallel calculation of $E$ use $K^a=1_{K>0}$ instead, by F1. Let $B_l$ be the binomial probability of $l$ nonblanks among $n$ trials at rate $\rho$. The conditional deficit at $l=0$ is $1-M^{a-1}$ and at $l=1$ is $1-q^{a-1}$, with exponent zero for the maximum norm.

For $l\ge2$, fix the words $x_1,\ldots,x_l$. Under the product reference the translations are independent uniform. Subtract the first translation, leaving $M^{l-1}$ equally likely relative translations. If the intersection of translated sets has size $J$, the conditional deficit before averaging translations is $(M/q)^l(J-J^a)/M$. Any nonzero relative translation forces $J\le1$ by distinct differences, so contributes zero. Only the all-zero shift vector remains. Thus with $K_l=|\bigcap_j A_{x_j}|$, the exact optimized score is
$$T(\pi)=B_0(1-M^{a-1})+B_1(1-q^{a-1})+
\sum_{l=2}^n B_l q^{-l}\mathbb E_{\pi^l}[K_l-K_l^a].$$
The analogous expression for $E$ follows by the indicated indicator substitution. No product law is used by the query algorithm.

### L2-D. Quantitative contradiction

Run the deterministic procedure on $U$. Include the constant and all scalar query coefficient functions from its transcript in $H$. If the number of queries plus one is at most $q^{t/4}$ then $k=\dim H\le q^{t/4}$. Apply L2-H and C with $\eta=q^{-4}$, so $c\le\sqrt2 q^{2-t/4}\le q^{-4}$ eventually. Obtain $P$ matching all replies exactly and with $\operatorname{TV}(P,D_\theta)\le3q^{-4}$ for some $\theta$. Induction on the transcript gives identical outputs. Any polynomial number of extra linear summaries, for example all pair overlaps, can be placed in the same span if included in the count. The number of available symbols is not supplied as a list of unknown masses.

For two words the expectation of $K$ is one under either $U$ or $D_\theta$. Replacing $K^a$ by $1_{K>0}$ costs at most $q^a-1=O((\log q)/M)$ under each law. Replacing $D_\theta$ by $P$ in the quadratic expectation of $K-K^a\in[0,q]$ costs at most $2q\operatorname{TV}(P,D_\theta)\le6q^{-3}$ by the product variation inequality. Since $t!=q^{o(1)}$, the L2-C gap gives
$$\left|\mathbb E_{P^2}(K-K^a)-\mathbb E_{U^2}(K-K^a)\right|\ge1/(8t!)$$
eventually. The same bound holds directly for the maximum-norm deficit. Also $B_2\ge1/(8q^2)$ from $\binom n2/n^2\ge1/4$ and $(1-\rho)^{n-2}\ge1-1/q$. The entire nonnegative tail $l\ge3$ is at most $q^{-2}\Pr[l\ge3]\le1/(6q^5)$ by the third factorial moment. Hence for either score
$$|T(P)-T(U)|\ge 1/(64 q^4 t!)-1/(6q^5)\ge1/(128 q^4 t!)>1/(2M)$$
for all sufficiently large $M$, uniformly in $n\ge2$. Two closed absolute-error intervals of radius $1/(4M)$ are disjoint. This proves the claimed obstruction at sketch level even with constant input scale. Taking $q\asymp M^{1/8}$, the query requirement exceeds any fixed power of $M$.

## Attempt history and literature

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, claim `6b152fa` | Compare deterministic likelihood compression, statistical queries, and counting | Fixed dimension and bounded statistical queries are well studied | The number of labels, observation alphabet and requested tolerance all vary here | References below |
| 2026-12-21, through `203026e` | Sign-symmetric binary words and support sparsification after exact queries | At two draws from complementary masks the probability of no surviving label is a collision probability | A support bound alone yields a gap of order reciprocal support. This is too small to exclude a polynomial at the P1 tolerance | Suggested a two-word test and a simultaneous symmetry action |
| Same | Translate words inside a set with distinct differences, then apply approximate rank for set disjointness | Exact reduction to agreement counts | A polarization argument for a fixed linear summary need not apply to adaptive summaries | L2-S and the alternative below |
| Same | Replace sparse supports by random coordinate permutations of a polynomial evaluation family and correct the replies | L2-H/C/D cover adaptive deterministic queries at the P1 tolerance | The tested probability gap shrinks. It does not make the two test-1 intervals disjoint | All four new sketches await independent review |

* [Bhattacharyya et al., Theorem 5 and Definition 7](https://arxiv.org/pdf/2502.10527#page=4) obtain a deterministic relative scheme for the overlap of two product distributions given their finite component distributions. Their scalar likelihood-ratio sparsification can address a binary comparison. The number of rival likelihoods in a common norm is unbounded here. [Fu, Theorem 1.2](https://arxiv.org/pdf/2609.24235#page=3) gives a deterministic relative estimate for the TV distance between two mixtures of finite products for fixed total component count $K$, with an $(n/\epsilon)^{2K}$ factor. Besides the component-count dependence, a relative estimate of a TV distance near one yields no relative estimate of its small complement.
* [Feldman and Ghazi, Theorem 1.1 and Definition 1.2](https://arxiv.org/pdf/1703.00066#page=4) compare query arities for a learning problem with the tolerance tied to the query count. [Feldman, Theorem 4.2](https://proceedings.mlr.press/v65/feldman17c/feldman17c.pdf#page=17) uses a reference transcript to derive a statistical-query lower bound. The reference-transcript strategy motivates L2-H. A small discrepancy alone would leave a gap here, since an exact integral distinguishes every nonzero discrepancy. The positive correction supplies equality.
* [Ezerman, Grassl and Solé, Section II, equation (2)](https://arxiv.org/pdf/0908.1669#page=1) give the standard MDS weight enumerator. Take length $q$, dimension $t$, distance $q-t+1$ and weight $q$, then divide by $q^t$. This yields the code probability in L2-C, since the difference of the two underlying polynomials is uniform and the permutations preserve agreement. The variance and exact perturbation require the additional arguments above. The determinant basis in L2-H is the standard Auerbach construction, also given in [Sanders, Lemma 5.5](https://people.maths.ox.ac.uk/~sanders/fdns/notes.pdf#page=29).
* [Sherstov, Theorems 2.6 and 8.1, equation (8.2)](https://arxiv.org/pdf/0906.4291#page=24) suggest an alternative restricted to fixed query lists. For two informative draws the scalar after rescaling is the quadratic mean of $K-K^a$. For equal summaries of $P,Q$ and fixed $y$, the laws $(P+\delta_y)/2,(Q+\delta_y)/2$ also have equal summaries. Subtracting the two quadratic comparisons recovers bounds for the linear $y$-column. The argument fails for adaptive queries because these mixtures can elicit different queries. L2-D avoids that issue and uses no approximate rank theorem.

## Tightness and cost

Write $S=1-E$ and $B$ for the full frozen mixture. X1 concerns the exact score. L2-D concerns numerical evaluation at a specific tolerance. It neither defeats X1 nor rules out other deterministic bounds.

| Test | Full mixture compared with $E$ | Exact power bound compared with mixture and $E$ | What L2-D rules out |
| --- | --- | --- | --- |
| Finite guarantee | F1 gives $1-\sqrt S\le B\le E$ | The exact $T$ lies in the same interval, hence $1-\sqrt{1-B}\le T\le 1-(1-B)^2$ | Polynomially many scalar queries for a universally valid P1 estimate of the actual score, even with b=1. Test 1 alone remains open in this model. |
| Error exponents | Both lower and upper limits equal those for $E$ on both ceiling paths by F1 | Same for $T$, including zeros, by X1 | No discrepancy in these limits follows from the precision gap |
| Success exponents | The exponential case can lose half by I3. Both linear limits vanish. | Both lower and upper limits agree with $S$ for $T$ in both regimes by X1. Linear limits vanish. | No exponent obstruction for other algorithms follows |
| Both endpoint sets | F1 preserves membership and boundaries on both grids | X1 likewise for the exact score, including empty sets and nonintervals | No endpoint-set obstruction follows |

For both growth laws all witnesses have $E\to1$. Conditional on at least two nonblanks the contribution to success is at most $\Pr[l\ge2]\le1/(2q^2)$, while exactly one contributes $B_1/q=O(1/q^2)$ to success, and zero contribute $B_0/M$. More precisely, the $l=2$ conditional success is between $1-1/q$ and one by L2-S. Since $B_1=(1+O(1/q))/q$ and $B_2=((n-1)/(2n)+O(1/q))/q^2$, this gives $S=(1+(n-1)/(2n)+O(1/q))/q^2$ uniformly in $n\ge2$. Thus both witnesses have success exponent $\gamma/4$ on exponential paths and zero on linear paths.

| Quantity | General n ≥ 2, large M | Exponential ceiling | Linear ceiling |
| --- | --- | --- | --- |
| Exact real integral calls required for the stated approximation | $\exp(\Omega((\log M)^{3/2}))$ | $\exp(\Omega_\gamma(n^{3/2}))$ | $\exp(\Omega_\gamma((\log n)^{3/2}))$ |
| Parameters and constraints | Free in the query bound. Translation already solves the M-coordinate simplex optimization here. | Same | Same |
| Work, precision and memory | At least one unit per call, arbitrary memory allowed, absolute target $1/(4M)$ takes $O(\log M)$ fractional bits and scale b=1. No separate memory lower bound. | $O_\gamma(n)$ fractional bits | $O_\gamma(\log n)$ fractional bits |

No bound is placed on integrand preparation, oracle internals or optimization. The lower bound holds even when those costs vanish. It concerns numerical evaluation from scalar calls. There is no lower bound here for the expression size of a parametric integral regarded as an entire function.

## Impossibility and recovery

The distinction is how often two independent word masks agree nowhere, after matching every scalar in the transcript. Any general procedure meeting the stated precision has to distinguish the constructed inputs. An additional two-word observable can distinguish the pair. It is not an admissible one-observation solution. For the displayed family a sufficient one-observation recovery is to query the inclusion probability $p_J=\Pr_\pi[J\subseteq A_X]$ for all subsets $J$ of the $q^2$ positions and symbols, retaining only sets with at most one symbol at each position. For $g(j)=j-j^a$, $g(0)=0$, set $b_j=\sum_{r=0}^j(-1)^{j-r}\binom jr g(r)$. Binomial inversion gives
$$\mathbb E g(K_l)=\sum_{j=1}^q b_j \sum_{|J|=j}p_J^l.$$
This uses at most $(q+1)^q$ calls, including the empty mask, and $O(nq(q+1)^q+q^2)$ arithmetic operations in the exact scalar model. It is an information recovery with superpolynomial cost. At $P$ target fractional bits, compute $p_J$, powers of integers for $g$ and the coefficients from approximations with $O(P+q\log(q+1)+\log(n+1))$ fractional bits and exact rational summation. Indeed $|b_j|\le q2^q$, the input errors in $g$ grow by at most $2^q$, and errors in $p_J$ grow by at most $n$ after clipping to $[0,1]$ and exponentiating. Include the two elementary baseline terms at the same precision. Rational bisection for the $(M+2)$th roots costs polynomial bit work in $P,n,M$ per value. A common denominator from dyadic terms, $q^n$ and $(nq)^n$ has polynomial bit length. Streaming the subset list requires only polynomial working space. The call bound is $\exp(O_\gamma(ne^{n\gamma/8}))$ under exponential growth and $\exp(O_\gamma(n^{1/8}\log n))$ under linear growth. The method uses only individual-law integrals. No minimality is claimed. Richer oracles, probabilistic guarantees such as T2 and coarser certificates remain distinct questions.

## Independent audit

Requested via the coordinator. A fresh auditor should challenge the truncation correction, variance under shared permutations, normalization of the conditional norm and the scope of the stated accuracy. No computed data are used.

## Formal verification

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| L2-H/C/S/D | No declarations yet. Mathematical quantifiers above. | Pending | Lean 4.37.0-rc1 per project. No command run. | Pending | Pending |

## Extension to relative approximation

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| L2-R | For every fixed $A>0$ there exists $\epsilon_A>0$ such that for every $n\ge2$ and all sufficiently large $M$, at most $M^A$ adaptive deterministic queries cannot uniformly achieve relative error $\epsilon_A$ for $T$ or separately $E$. Both candidates share a positive overlap scale $b=O(\log M)$ and a risk lower bound with $O(n\log M)$ bits. | sketch | Change the rate of nonblanks and retain two-position marginals | L2-H/C/S with fixed $t$ |
| L2-B | If indicators of agreement on the active word positions are $t$-wise independent Bernoulli variables of common success probability $p$, with $t\ge4$, agreement count $K$ and mean $\lambda\le1$, then the relative deviation of $\mathbb E(K-1_{K>0})$ from the fully independent value is at most $12/t!$ when the independent value is positive. | sketch | Alternating bounds below | Elementary inclusion-exclusion |

### L2-R. Isolating two informative observations

After L2-D the obstruction to relative precision was that blanks dominated the risk. To change this, keep $q$ as in L2-S but fix an integer $t>\max(40,32A+8)$ independent of $q$. All inequalities of L2-C hold eventually with this choice as well, since they only used $t\ge2$, $t^2/q\to0$ and $t=o(\log q)$. Include in the matched span $H$ every indicator fixing two word positions to given symbols. This costs at most $q^4$ additional dimensions, so $k\le 1+M^A+q^4\le q^{t/4}$ eventually, since $M<(2q)^8$. Use L2-H with the same $\eta$ and $c$ as before. The law $P$ thus matches all two-position marginals of $U$ exactly, including each individual position.

Use the same translated-mask experiment, now with
$$L=q^2\lfloor\sqrt q\rfloor,\qquad \rho=L/(n+L),\qquad B_l=\binom nl\rho^l(1-\rho)^{n-l}.$$
The formula of L2-S holds at this $\rho$ by the identical conditional calculation. The blank mass is at least $1/(1+L)$, a shared lower bound on every one-observation overlap. The blank-only event gives $E\ge(1-1/M)(1+L)^{-n}$, so a shared dyadic lower bound uses $O(n\log M)$ bits. Neither scale need depend on which of $U,P$ was chosen.

Normalize $T$ or $E$ by dividing by $B_2/q^2$. The contribution at $l=2$ is exactly $\mathbb E[K-K^a]$ or its maximum-norm counterpart. Both laws have $\mathbb E K=1$. Thus for $E$ this contribution equals $\Pr(K=0)$, and for $T$ it differs from that probability by at most $q^a-1$. The contribution for $U$ tends to $e^{-1}$ and for $P$ differs from it by at least $1/(8t!)$ for large $q$, as in L2-D. Both contributions lie in $[0,1]$.

The other terms are negligible uniformly in $n$. The binomial ratios satisfy
$$B_1/B_2=2n/((n-1)L)\le4/L,\quad B_0/B_2\le4/L^2,\quad
B_l/B_2\le 2L^{l-2}/l!\quad(l\ge3).$$
For either word law the expected number of agreeing pairs of positions among $l$ independent words equals
$$\mathbb E\binom{K_l}2=\binom q2 q^{2-2l}.$$
This follows by summing the $l$th powers of the $q^2$ two-position symbol probabilities for each pair of positions. For nonnegative integer $k$, both $k-k^a$ and $k-1_{k>0}$ lie between zero and $\binom k2$. Hence after normalization the entire contribution outside $l=2$ is nonnegative and at most
$$4q^2(1/L+1/L^2)+\sum_{l=3}^n (L/q^3)^{l-2}/l!=O(q^{-1/2}).$$
This includes $n=2$ with no upper tail. It is eventually below $1/(16t!)$. Each normalized score is at most two and the normalized difference is at least $1/(16t!)$. Identical answers cannot achieve even the fixed relative accuracy $\epsilon_A=1/(128t!)$, since the sum of the two allowed normalized errors is at most $4\epsilon_A$. This also applies to one-sided relative guarantees of the same size. Constants depend on $A$, and this dependence is essential to the argument.

Thus no fixed polynomial in $n,M,b$ and the bits in the supplied scale can ensure relative error tending to zero on every array in either regime. For such a polynomial, choose $A$ absorbing its degree along the path, where $n=O_\gamma(M)$, then fix $t$ and the pair of arrays cellwise. At each cell one of the two candidates violates the relative tolerance. Taking that candidate in each cell gives one failing array. Likewise a deterministic scheme with polynomial query bound in those arguments and $1/\epsilon$ for all requested relative tolerances would have an exponent independent of fixed $\epsilon$. Choose $A$ strictly larger than that exponent along the path and then set $\epsilon=\epsilon_A$. Any fixed coefficient depending on $\epsilon_A$ is absorbed eventually. The same contradiction holds already at $n=2$. This does not exclude algorithms whose polynomial degree depends on a fixed tolerance.

**Four tests and growth for L2-R.** Both candidates have $E,T=\Theta_t(B_2/q^2)$ by the same estimates and the code probability formula. For the lower bound, the code probability differs from the uniform one by at most $2/t!$ for large $q$ by the alternating remainder and the explicit collision term. Since
$$B_2=\frac{n-1}{2n}L^2(1+L/n)^{-n},$$
both risks tend to zero for every positive rate. On exponential paths $\log(1+L/n)\to\infty$ and $\log(L^2/q^2)/n$ stays bounded, so both lower and upper error exponents are infinite. On linear paths $L=\Theta_\gamma(n^{5/16})$, $n\log(1+L/n)\sim L$, and both error exponents vanish. All success exponents vanish. All positive rates are reliable and none are strong-converse rates, including any positive boundary. F1 gives these same conclusions for the full mixture. The query lower bound for any prescribed polynomial degree on these cells uses scale $b=O_\gamma(n)$ in the exponential regime and $b=O_\gamma(\log n)$ in the linear regime. Corresponding risk-scale bit counts are $O_\gamma(n^2)$ and $O_\gamma(n\log n)$. Optimization, arithmetic and memory are still free. L2-R does not force incompatible answers to the finite square-root comparison and it gives no discrepancy for either exponent or rate-set test.

### L2-B. Why a larger collision atom alone does not give a finite comparison obstruction

For $m$ positions and agreement indicators with the claimed $t$-wise independence, $\mathbb E\binom Kj=\binom mj p^j$ for $j\le t$. The alternating truncations of inclusion-exclusion for $K=0$ at orders $t-1$ and $t$ give common upper and lower bounds of width at most $\lambda^t/t!$ for both laws. This follows pointwise from $\sum_{j=0}^u(-1)^j\binom kj=(-1)^u\binom{k-1}u$ when $k>0$. Since both means agree, the same bound applies to the difference in $\mathbb E(K-1_{K>0})$. At $m\ge2$ and $0<\lambda\le1$, the independent value is at least the probability of exactly two agreements, $\binom m2 p^2(1-p)^{m-2}\ge\lambda^2/12$. Indeed $(1-p)^{m-2}\ge(1-1/m)^{m-2}\ge e^{-1}$ and $(m-1)/(2m)\ge1/4$. The stated relative bound follows. When $m<t$ the laws already agree. Any identical extreme tail added to both laws only dilutes this relative effect. A different construction could change the common factorial moments away from the binomial ones. This calculation does not exclude that possibility.

## Outcome

The L2-H/C/S/D and L2-R/B claims are unverified sketches, pending independent review, Lean types, proof, axiom audit and replay. No computational experiment is claimed. The original four tests remain open for deterministic evaluation with an explicit overlap scale. The lower bound is specific to the actual precision of the power or risk estimate. A coarser one-sided certificate can meet the tests without converging in relative error. A distinct next step is to replace the binomial reference agreement counts by a correlated family with a broad distribution of intersection sizes, while retaining a small second-moment discrepancy for every unary test. The first check is whether the hidden-law perturbation can change the ratio of the two expected excess counts by more than two. The whole distinction must survive optimization and the same positive scale. Refer to the [shared board](../BOARD.md) for audits and subsequent attempts.
