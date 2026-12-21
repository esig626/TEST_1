# How many exact one-observation integrals determine minimax error?

## Abstract

A deterministic procedure can integrate any real function of one observation and the full vector of normalized likelihoods. Even with exact replies, every fixed polynomial query budget in the number $M$ of labels fails to guarantee absolute error $1/(4M)$ for minimax identification risk or for an optimized power approximation. This holds for every sample size $n\ge2$ once $M$ is sufficiently large. A separate construction rules out a positive relative tolerance depending on the polynomial degree. Both results apply to polynomial budgets in $n+M$ along the exponential and linear growth paths. The distinction hidden by the queries is the probability that two independent words agree nowhere. In the absolute construction for general $n$, an explicit number computed without queries still satisfies the usual square-root comparison with the risk.

## 1. Targets and information

For $M\ge2$ probability laws $R_i$ on a common measurable space, a fixed unknown label $i$ generates $n\ge1$ independent observations. Write
$$
R=\inf_K\max_i\sum_{j\ne i}\int K_j\,dR_i^{\otimes n}.
$$
The same measurable randomized rule $K$ is used under every label, with nonnegative entries summing to one at every sample. This is the [original minimax risk](../../Statement.lean#L28-L75). Randomization in this decision problem is unrestricted. Determinism below refers to the procedure estimating its value.

Put $\mu=M^{-1}\sum_i R_i$, $r_i=dR_i/d\mu$ and $r_i^{(n)}(z)=\prod_{\ell=1}^n r_i(z_\ell)$. For $p\ge1$ let
$$
S_p=1-\inf_{v\in\Delta_M}\int
\left(\sum_i (v_i r_i^{(n)}(z))^p\right)^{1/p}\,d\mu^{\otimes n}(z),
\qquad T=S_{M+2}.
$$
Here $\Delta_M$ includes zero weights. Set $S_0=R$, using zero as a flag for the maximum in place of the power norm. The [minimax dual formula](mixture.md) justifies this convention. These product integrals define the targets.

For every experiment,
$$
0\le R-T\le R/(M+2)\le 1/M. \tag{1}
$$
Indeed the maximum of a nonnegative vector is bounded by its $p$-norm, which in turn is at most its maximum to the power $1-1/p$ times its sum to the power $1/p$. The integrated sum is one. Hölder's inequality at a minimizing vector for the maximum gives $1-T\le(1-R)^{1-b}$ for $b=1/(M+2)$. Weighted arithmetic–geometric mean bounds this by $(1-b)(1-R)+b$.

One query chooses a real function $h$ and receives the exact scalar
$$
\int h\big(z,(r_i(z))_{i=1}^M\big)\,d\mu(z). \tag{2}
$$
All examples are finite with measurable singletons. Arbitrary finite real values on the atoms are allowed. A deterministic tree of depth at most $k$ may stop early and choose later queries by arbitrary functions of the replies. Computation, preparation from public data, precision and memory are free. The tree has no separate access to the masses of $\mu$, a sampler, joint observations, function-valued replies or other experiments.

### Theorem 1. Polynomial query budgets

For integers $a\ge1$ set
$$
t=32a+1,\qquad \varepsilon_t=\frac{1}{128t!},\qquad
m=288t!,\qquad L_a=4t^2+1361t!+18(48t!)^3+4.
$$
Fix $n\ge2$ and $k\le M^a$. Under each size condition below there is a public design of the form in Section 2. For **every** tree of depth at most $k$ with real output $y$, some admissible hidden law forces both errors displayed in that row.

| Criterion | Sufficient size | Errors on the same input |
| --- | --- | --- |
| Absolute | $M\ge(2L_a)^8$ | $\lvert y-R\rvert>1/(4M)$ and $\lvert y-T\rvert>1/(4M)$ |
| Relative | $M\ge(2(L_a+m^2))^8$ | $\lvert y-R\rvert>\varepsilon_t R$ and $\lvert y-T\rvert>\varepsilon_t T$ |

The designs use a field of size $q$ with $q^8\le M\le q^{16}$. The hidden law on words has all the one- and two-position marginals of the uniform law. The design, these marginals and lower bounds on the overlaps $\int\min(r_i,r_j)\,d\mu$ can be given in advance. Every overlap is at least $1/2$ in the absolute construction. In the relative construction every overlap is at least $1/(1+M)$ and $R\ge (1-1/M)(1+M)^{-n}$ even without the marginal promise.

For each integer $a\ge0$, each $\gamma>0$ and either
$$
M_n=\lceil e^{n\gamma}\rceil\quad\text{or}\quad M_n=\lceil n\gamma\rceil,
$$
both conclusions hold separately for all sufficiently large $n$ at depth $(n+M_n)^a$, using $t=32(3a+1)+1$ for relative precision. Only $M_n\ge2$ is relevant. The starting index may depend on $\gamma$. These are statements about each pair $(n,M_n)$. The design precedes the tree, and the hidden law may depend on it. There is no assertion that a single hidden law defeats every tree.

The proof occupies Sections 2–6. The key is to make the queries linear in the unknown probabilities while retaining a quadratic term in the risk.

## 2. An experiment with translated sets of labels

Let $F$ have $q\ge1$ elements, put $X=F^F$ and let $P$ be a probability on $X$ with arbitrary real masses. A public design specifies a probability $\rho\in[0,1]$ and a $q$-element set $C_x\subseteq\mathbb Z/M\mathbb Z$ for each word $x$. Call $C_x$ a mask. Under label $i$, a blank has probability $1-\rho$, and
$$
R_i(x,u)=\frac{\rho P(x)}q\,\mathbf1_{\{i-u\in C_x\}},\qquad u\in\mathbb Z/M\mathbb Z .
$$
There are $q$ possible shifts for each $i,x$, so this is a probability law. There are also $q$ possible labels for each $x,u$. Hence the mean mass at $(x,u)$ is $\rho P(x)/M$. At positive mass the likelihood vector is $(M/q)\mathbf1_{C_x+u}$, and on a positive-mass blank it is $\mathbf1$. Null atoms contribute zero. Consequently (2) equals
$$
(1-\rho)h(\mathrm{blank},\mathbf1)
+\sum_x P(x)\frac{\rho}{M}\sum_u h\big((x,u),(M/q)\mathbf1_{C_x+u}\big). \tag{3}
$$
The blank alone gives overlap at least $1-\rho$.

**Proposition 2.** For $M\ge4q^6$ there are masks for which $\lvert C_x\cap C_y\rvert$ counts the positions where $x,y$ agree. For independently drawn words $X_1,\ldots,X_j$ of law $P$, write
$$
K_j=\left|\bigcap_{\ell=1}^j C_{X_\ell}\right|,\quad
g_0(s)=s-\mathbf1_{\{s>0\}},\quad g_p(s)=s-s^{1/p}\quad(p\ge1),
\quad u_j(p)=\mathbb E g_p(K_j).
$$
With $B_j=\binom nj(1-\rho)^{n-j}\rho^j$, the exact optimized values satisfy
$$
S_p=B_0\frac{g_p(M)}M+\sum_{j=1}^n B_j q^{-j}u_j(p),\qquad p=0\ \text{or}\ p\ge1. \tag{4}
$$
In particular $u_1(p)=g_p(q)$ and $R\ge(1-\rho)^n(1-1/M)$.

**Proof.** Number the position-symbol pairs by $0\le v<d=q^2$ and encode $v$ as $2d^2v+v^2$ modulo $M$. A mask comprises the codes of the $q$ pairs in its word. Every sum of two codes is below $4d^3\le M$. Division by $2d^2$ recovers the sum of the indices and the remainder gives the sum of their squares. This determines the unordered pair. Thus every nonzero difference has at most one ordered representation. Masks with different shifts can share at most one label. With equal shifts their intersection counts agreements by injectivity.

Translating the observed shifts implements any cyclic translation of the labels. On the finite sample space the integrated objective is the sum of norms of the vectors of weighted sample masses, using the maximum when $p=0$. The objective is convex in the weights and invariant under cyclic shifts. Averaging any weight vector over those shifts gives uniform weights with no larger value. This proves optimality over the whole simplex.

For a given sample the labels in the intersection of the translated masks all have equal sample mass, the product of the factors $1-\rho$ and $\rho P(x)/q$. All other labels have mass zero. Subtract the norm from the sum of the uniformly weighted coordinates, which integrates to one before subtraction. For $s$ surviving labels the difference is the common mass times $g_p(s)/M$. Blanks impose no restriction. Different shifts contribute zero because $g_p(0)=g_p(1)=0$. For $j\ge1$ nonblanks with equal shifts the $M$ possible shifts cancel the factor $1/M$. Choosing the $j$ positions gives (4). All terms are nonnegative. $\square$

## 3. Exact replies with different agreement probabilities

Let $U$ be uniform on $X$. Call $P$ matched if for every ordered pair of positions, including repeated positions, the joint law of the two symbols agrees with $U$. For two independent words of law $P$ define $Z(P)=\Pr(K_2=0)$. For matched $P$, each position agrees with probability $1/q$, so $\mathbb E K_2=1$ and
$$
u_2(0)=Z(P). \tag{5}
$$
This identity uses the maximum, with no corresponding substitution for $u_2(p)$ at positive orders.

**Lemma 3.** Let $F$ be a finite field. For integers $t,k\ge0$ assume
$$
t\ge2,\qquad q\ge4t^2,\qquad
2(k+q^4+1)^2(48t!)^3\le q^t. \tag{6}
$$
For every deterministic tree making at most $k$ affine scalar queries of $P$, some matched $P$ gives the same output as $U$ with
$$
|Z(P)-Z(U)|\ge\frac1{8t!}.
$$
The output type can be arbitrary. This applies to (3).

**Proof.** Run the tree on $U$. Span the at most $k$ coefficient functions along this path, the constant one and the at most $q^4$ indicators for prescribed symbols at two prescribed positions. Denote the resulting space by $H$, its dimension by $D$ and expectation under a law $A$ by $Ah$. Exact equality $Ph=Uh$ on $H$ forces all these replies to agree, by induction through the tree. We construct such a $P$ in three steps.

**A family with a gap.** Evaluate a uniformly chosen polynomial of degree less than $t$ at the $q$ field elements. Permute the symbols separately at each position by a fixed tuple $\theta$. Write $D_\theta$ for the word law. Evaluation at any $t$ positions is bijective on the $q^t$ coefficient vectors by the root bound, so projections on at most $t$ positions are uniform. Use the same permutations on two independent draws. The agreement count $K$ is either less than $t$ or equal to $q$, with probability $q^{-t}$ of the latter. Both this count and the uniform-word count satisfy $\mathbb E\binom Kj=a_j=\binom qj q^{-j}$ through $j=t$, by summing over sets of positions.

Write $s_t=\sum_{j<t}(-1)^j a_j$. For $K>0$, summing $(-1)^j\binom Kj$ through $j=b$ gives $(-1)^b\binom{K-1}b$ by Pascal's identity. The sum is one at zero. Taking $b=t-1$ gives
$$
Z(D_\theta)=s_t+(-1)^t\binom{q-1}{t-1}q^{-t}.
$$
For uniform words the moments hold through $t+1$. Taking $b=t,t+1$ bounds $(-1)^t(Z(U)-s_t)$ between $a_t-a_{t+1}$ and $a_t$. The correction for the polynomial law is $(t/q)a_t$, while $a_{t+1}\le a_t/3$, $t/q\le1/4$ and $1\ge t!a_t\ge(1-t/q)^t\ge3/4$. Thus
$$
\frac1{4t!}\le |Z(U)-Z(D_\theta)|\le\frac1{t!}. \tag{7}
$$

**A second moment bound.** Choose the permutations independently and uniformly. For every real $h$ on words,
$$
\mathbb E_\theta(D_\theta h-Uh)^2\le(q-1)^{-t}U(h^2)\le\delta U(h^2),\qquad \delta=2/q^t. \tag{8}
$$
Here is the projection calculation. Set $C(a,b)=q\mathbf1_{\{a=b\}}-1$ and $J_S(x,y)=\prod_{i\in S}C(x_i,y_i)$ for sets of positions $S$. With $x,y$ independent of law $A$, define
$$
Q_S(A,h)=\mathbb E[J_S(x,y)h(x)h(y)].
$$
For uniform $z$, the identity $\mathbb E_z J_S(z,x)J_S(z,y)=J_S(x,y)$ follows coordinatewise, so each form is an average of squares. Also
$$
\sum_{S\subseteq B}J_S(x,y)=q^{|B|}\mathbf1_{\{x_B=y_B\}}.
$$
Let $D_0$ denote the unpermuted polynomial law. When $|B|\le t$ the right side has expectation one under two copies of $D_0$. The empty set accounts for one, so $Q_S(D_0,1)=0$ for $1\le |S|\le t$. For larger $S$ choose $B\subset S$ of size $t$ and put $L=S\setminus B$. Nonnegativity gives
$$
Q_S(D_0,1)\le\sum_{I\subseteq B}Q_{I\cup L}(D_0,1)
=\mathbb E[q^t\mathbf1_{\{x_B=y_B\}}J_L(x,y)]
\le(q-1)^{|L|}.
$$

For a single uniform permutation $\sigma$,
$$
\mathbb E_\sigma C(\sigma a,u)C(\sigma b,v)=C(a,b)C(u,v)/(q-1).
$$
For $a=b$ this is the reproducing identity. For fixed $a$ the off-diagonal values are equal by symmetry and the sum over $b$ vanishes. The density of a point mass at $\sigma a$ relative to uniform at $u$ is $1+C(\sigma a,u)$. Expanding the two permuted word densities, using the last identity and independence across positions, gives
$$
\mathbb E_\theta (D_\theta h)^2
=\sum_{S\subseteq F}\frac{Q_S(D_0,1)}{(q-1)^{|S|}}Q_S(U,h).
$$
The empty term vanishes for $h-Uh$, and the full sum of $Q_S(U,h-Uh)$ equals $U((h-Uh)^2)$ by the block identity. Bounding the other coefficients by $(q-1)^{-t}$ gives (8), since $(1-1/q)^t\ge1-t/q\ge1/2$.

**Positive correction.** Set $\eta=1/(48t!)$. In the unit ball of $H$ for the norm $U|h|$, take a basis $b_1,\ldots,b_D$ maximizing absolute determinant in fixed coordinates. The ball is compact because $U$ is strictly positive, and the maximum is positive by rescaling a basis. Replacing one column at a time shows that every coordinate of $h$ in this basis is bounded in absolute value by $U|h|$. Put $s=\sum_j|b_j|$ and $G=\{s\le D/\eta\}$. Then $Us\le D$, $U(G^c)\le\eta$ and
$$
U(h^2\mathbf1_G)\le(D/\eta)(U|h|)^2\qquad(h\in H).
$$
Indeed $|h|\le sU|h|$. Apply (8) to an orthonormal basis of $\{\mathbf1_G h:h\in H\}$ in $L^2(U)$. The expected sum of squared discrepancies is at most $D\delta$. Choose one $\theta$ attaining at most that value and write $A=D_\theta$. Cauchy–Schwarz gives
$$
|(A-U)(\mathbf1_G h)|\le c\,U|h|,\qquad c=D\sqrt{\delta/\eta}.
$$
Hahn–Banach extends this functional on $H$ to a signed vector $\alpha$ with $|\alpha(x)|\le cU(x)$ by testing singletons. Define
$$
P=\frac{\mathbf1_G(A-U)+(1+c)U-\alpha}{1+c}.
$$
It agrees with $U$ on $H$, has mass one by the constant test and dominates $\mathbf1_G A/(1+c)$. In particular it is nonnegative. The constant test also gives $A(G)\ge U(G)-c$. The common submeasure bound for total variation yields
$$
\frac12\sum_x |P(x)-A(x)|\le1-\frac{A(G)}{1+c}
\le\frac{\eta+2c}{1+c}\le3\eta=\frac1{16t!},
$$
where $c\le\eta$ follows from (6) and $D\le k+q^4+1$. Changing the two draws one at a time changes $Z$ by at most twice this total variation. Combining with (7) proves the lemma. $\square$

## 4. Absolute error and a common coarse answer

Throughout Sections 4–5 take $n\ge2$, the masks of Proposition 2 with $M\ge4q^6$ and the field and query budget of (6). Write $\varepsilon_t=1/(128t!)$ for any such $t$. A useful estimate for every matched $P$ is
$$
0\le u_{\ell+1}(p)\le\binom q2 q^{-2\ell},\qquad
u_{\ell+2}(p)\le \tfrac12 q^{-2\ell},\qquad \ell\ge0. \tag{9}
$$
Fix the first word. Each unordered pair of its mask entries specifies a symbol at each of two distinct positions. The probability that both entries survive $\ell$ further independent words is $q^{-2\ell}$ by the marginal promise. The expected number of surviving pairs is therefore exactly $\binom q2 q^{-2\ell}$. Use $0\le g_p(s)\le g_0(s)\le\binom s2$ and average over the first word.

**Two observations.** At $n=2$ and $\rho=1/2$, (4)–(5) give
$$
R(P)=\tfrac14(1-1/M)+\tfrac12(1-1/q)+\frac{Z(P)}{4q^2}.
$$
By Lemma 3 the same tree output is possible on $U$ and a matched $P$ with risk difference at least $1/(32q^2t!)$. If $M>80q^2t!$ this exceeds $2\cdot5/(4M)$. One real output must then miss the risk by more than $5/(4M)$ on one input, and (1) gives a miss larger than $1/(4M)$ for both targets there. For any integer $a\ge1$ this occurs at arbitrarily large $M=q^8$ with $k=M^a$. Take $t=16a+1$ and any prime $q\ge4t^2+80t!+18(48t!)^3+2$. The left side of the budget in (6) is at most $18(48t!)^3q^{16a}\le q^t$.

**Proposition 4.** For all $n\ge2$ now use $\rho=1/(2n)$ and suppose $q\ge512t!$. Every tree with real output has a matched $P$ giving the same output as $U$ with
$$
|R(P)-R(U)|\ge\frac1{512q^2t!}. \tag{10}
$$
Yet the public quantity $A=B_0(1-1/M)+B_1(1-1/q)$ satisfies, simultaneously for every matched law on this design,
$$
\frac14\le A\le R\le A+\frac2{q^2},\qquad
R\le\frac{63}{64},\qquad 1-\sqrt{1-R}\le A. \tag{11}
$$

**Proof.** Bernoulli's inequality gives $B_0\ge1/2$. Since $\binom n2\rho^2=(n-1)/(8n)\ge1/16$, we have $B_2\ge1/32$. By (4), (5) and (9),
$$
R(P)=A+B_2Z(P)/q^2+e(P),\qquad 0\le e(P)\le q^{-3}.
$$
Indeed the terms with $j\ge3$ have $u_j(0)\le1$ and $\sum_j B_j=1$. The difference between two such remainders costs at most $q^{-3}$. Lemma 3 therefore gives a gap of at least $1/(256q^2t!)-q^{-3}$, proving (10).

We have $A\ge B_0/2\ge1/4$ and $1-A\ge B_2\ge1/32$. As $q\ge16$,
$$
0\le R-A\le2/q^2\le1/128\le A(1-A).
$$
This implies $R\le63/64$ and $(1-A)^2\le1-R$, proving (11). $\square$

When $M>1280q^2t!$, (10) exceeds $2\cdot5/(4M)$, so the two-observation argument using (1) applies again. The blank mass gives overlaps of at least $1/2$. The estimate $A$ in (11) uses no queries.

## 5. Relative error

For relative accuracy we increase the weight of the two-word term in (4) compared with the public terms. Take $m\ge2$, $m^2\le q$ and set
$$
\rho=\frac{mq^2}{n+mq^2},\qquad b_j=B_j/q^j,\qquad w=b_2>0 .
$$

**Proposition 5.** For every matched $P$ and $p=0$ or $p\ge1$,
$$
0\le S_p/w-u_2(p)\le 9/m. \tag{12}
$$
At $m=288t!$, every tree with real output has a matched $P$ giving the same output as $U$, with both risks at most $w$ and
$$
|R(P)-R(U)|\ge8\varepsilon_t w.
$$

**Proof.** Write $r=n(\rho/q)/(1-\rho)=mq$ and $d=r/q^2=m/q\le1/m$. Since $n^2\le4\binom n2$, the terms $j=0,1$ in (4) divided by $w$ total at most $4/r^2+4q/r$, using $g_p(M)\le M$ and $g_p(q)\le q$. For $1\le\ell\le n-2$, the ratio of binomial coefficients gives
$$
\frac{b_{\ell+2}}w\le\frac{2r^\ell}{(\ell+2)!},\qquad
\frac{b_{\ell+2}u_{\ell+2}(p)}w\le\frac{d^\ell}{(\ell+2)!}
$$
by (9). The bounds $d^\ell/(\ell+2)!$ sum to at most $d/3$, since $(\ell+2)!\ge6$ and $d\le1/2$. Thus $4/r^2+4q/r+d/3\le9/m$ proves (12), including $n=2$.

For the specified $m$, $9/m=4\varepsilon_t$. By (5), (9) and (12), $R/w\le1/2+4\varepsilon_t\le1$. Lemma 3 separates the two values of $Z$ by at least $16\varepsilon_t$. Allowing $4\varepsilon_t$ for each remainder leaves the claimed separation. $\square$

Assume now $q^8\le M\le q^{16}$. Then $128t!\le M$ and $mq^2\le q^3\le M$. The common real output must have $|y-R|>3\varepsilon_t w$ on one input. There $0\le R-T\le\varepsilon_t R\le\varepsilon_t w$ by (1). Hence $|y-R|>\varepsilon_t R$ and $|y-T|>\varepsilon_t T$. The blank mass is at least $1/(1+mq^2)\ge1/(1+M)$, giving both public lower bounds of Theorem 1 by Proposition 2.

## 6. Proof of Theorem 1 and scope

Take $t=32a+1$ for $a\ge1$. Use $L=L_a$ for absolute precision or $L=L_a+m^2$ with $m=288t!$ for relative precision. If $M\ge(2L)^8$, let $j$ be the largest integer with $(2j)^8\le M$. Bertrand's postulate gives a prime $j<q\le2j$. Then
$$
q\ge L,\qquad q^8\le M<(2q)^8\le q^{16}.
$$
Use the field of residues modulo $q$. The size conditions of Section 4 hold, including $1280q^2t!<M$, and in the relative case $q\ge m^2$. Since $k\le M^a\le q^{16a}$, the budget in (6) follows from
$$
2(k+q^4+1)^2(48t!)^3\le18(48t!)^3q^{32a}\le q^t .
$$
This proves both finite conclusions.

For either ceiling path $M=M_n\ge n\gamma$ and eventually $M\ge\max(2,1/\gamma)$. Then $n\le M^2$ and $(n+M)^a\le M^{3a}$. Apply the finite result with exponent $3a+1$, covering $a=0$ too. This proves Theorem 1. $\square$

The excluded budget is $(n+\lceil e^{n\gamma}\rceil)^a$ on the exponential path and $(n+\lceil n\gamma\rceil)^a$ on the linear path. The relative result chooses a tolerance **after** the degree is fixed. It supplies no universal tolerance defeating all polynomial degrees. The two designs use different values of $\rho$. The common estimate (11) pertains to the absolute construction in Proposition 4.

The query count concerns estimating either of two particular numbers. The [full optimized Rényi mixture converse](../../Statement.lean#L93-L118) is a different quantity. No lower bound for its evaluation follows here. The separations also leave open the cost of meeting the square-root comparison, preserving lower and upper limits of error or success exponents, and identifying the rates where risk tends to zero or one. They give no lower bound on memory, on randomized procedures with a probability of failure, or on procedures supplied with the hidden masses. The statistic $Z$ identifies the distinction in Lemma 3. Formula (4) shows how the full word law determines both targets.

## 7. Relation to previous work

* After (3) the queries are adaptive linear information, absorbing the offset using total mass one. The dependence on previous exact values is the one in [Hinrichs, Novak and Woźniakowski, equation (1) and the definition on p. 3](https://arxiv.org/pdf/1106.2945#page=3). [Feldman, proof of Theorem 4.2](https://proceedings.mlr.press/v65/feldman17c/feldman17c.pdf#page=17) also runs a procedure on a reference distribution. His statistical queries use bounded tests and positive tolerance. Here even an arbitrarily small nonzero difference could change the next query. The positive correction in Lemma 3 ensures equality.
* The formula for $Z(D_\theta)$ is the full-weight case of the maximum distance separable code enumerator in [Ezerman, Grassl and Solé, Section II, equation (2)](https://arxiv.org/pdf/0908.1669#page=1). Take length and weight $q$, dimension $t$ and distance $q-t+1$, and divide the count by $q^t$. The difference of two independent uniform polynomial evaluations before permutation is uniform on the linear code. The shared permutations preserve equality.
* For a set of $t+1$ positions, $Q_S(D_0,1)\le q-1$ agrees with [Grömping and Xu, equation (2) and Corollary 1(ii)](https://arxiv.org/pdf/1405.7145#page=6). With contrasts orthonormal under the uniform symbol law, the sum of their nonconstant outer products is $C$. Thus the sum of squared mean interaction contrasts is precisely $Q_S(D_0,1)$. The block sum in Section 3 also bounds larger sets.
* At a fixed auxiliary label distribution $v$ and $p>1$, the integrated norm equals $\exp((1-p)H_p(I\mid Z^n)/p)$ with natural logarithms. The maximum gives $\exp(-H_\infty(I\mid Z^n))$. These are the posterior formulas in [Sason and Verdú, Definition 3, equations (15) and (21)](https://arxiv.org/pdf/1701.01974#page=5) after multiplication by the sample density. The minimax problem requires the optimization over $v$.
* [Bhattacharyya et al., Theorem 5 and Algorithm 1](https://arxiv.org/pdf/2502.10527#page=4) give a deterministic fully polynomial approximation scheme for the similarity of two product distributions presented by their component distributions. Theorem 1 concerns a growing number of labels with hidden masses accessed by (2).

The result here combines exact matching, translated masks and control of the higher intersections to separate the optimized targets. We make no priority claim.

## 8. Formal correspondence

All theorem and proof references in the table are at revision `e6d54751e28e28951636cb60de9268a63b46d5d1851686dbfeaf93e30be90d79`. The exported theorem is [`MinimaxTesting.costObstruction`](../../Statement/CostObstruction.lean#L258-L270) in `Statement.CostObstruction`. The [verification log](../logs/cost-obstruction-e6d5475.log) records the axiom audit and both kernel replays. The six propositions in the middle column give the exact scope. Named proof steps in the last column are dependencies of the joint proof. All names omit `MinimaxTesting.`.

| Result | Exported scope | Proof declarations |
| --- | --- | --- |
| Theorem 1, absolute | [`Agreement.AbsoluteResults`](../../Statement/CostObstruction.lean#L232-L254) | [`Agreement.precision_scope`](../../Statement/AgreementCoarse.lean#L140), [`Difficult`, `difficult_large`, `difficult_paths`](../../Statement/AgreementPaths.lean#L20-L99) |
| Theorem 1, relative | [`Mask.RelativeResults`](../../Statement/CostObstruction.lean#L195-L224) | [`Mask.RelativeHard`, `relative_field`, `relative_large`, `relative_paths`, `relative_obstruction`](../../Statement/MaskRelativePaths.lean#L21-L131) |
| Theorem 1, common size arguments | Absolute and relative scopes | [`Agreement.prime_scale`, `fieldFloor`, `scale_budget`, `path_budget`](../../Statement/AgreementScale.lean#L16-L64), [`Realization.size`](../../Statement/RatePaths.lean#L11-L15) |
| (1) | Relative and two-observation scopes | [`Experiment.dual`](../../Statement/FormalDual.lean#L136), [`Experiment.powerConverse_bounds`](../../Statement/PowerFinite.lean#L65), [`Mask.relative_accuracy`](../../Statement/MaskRelative.lean#L17), [`Agreement.score_accuracy`](../../Statement/AgreementAccuracy.lean#L17) |
| (2)–(4), Proposition 2 | [`Mask.MaskResults`](../../Statement/CostObstruction.lean#L86-L113) | [`Mask.realization`](../../Statement/MaskResult.lean#L15), [`flat_min`](../../Statement/MaskSymmetry.lean#L78), [`row_query`, `row_overlap`](../../Statement/MaskExperiment.lean#L166-L185), [`score_series`](../../Statement/MaskExpansion.lean#L130), [`words_separated`, `words_pair`](../../Statement/MaskSeries.lean#L127-L145) |
| (5)–(8), Lemma 3 | [`Agreement.WordResults`](../../Statement/CostObstruction.lean#L21-L78) | [`Agreement.agreement_bundle`](../../Statement/AgreementBundle.lean#L15), [`polynomial_separation`](../../Statement/AgreementWords.lean#L209), [`coefficient_bound`](../../Statement/AgreementProjection.lean#L163), [`permute_variance`](../../Statement/AgreementPermutation.lean#L147) |
| Lemma 3, correction and adaptivity | Word scope | [`Correction.variance_correction`](../../Statement/PositiveCorrectionVariance.lean#L114), [`Agreement.matched_gap`](../../Statement/AgreementCorrection.lean#L113), [`Probe.trace`, `adaptive_pairs`, `SamePairs.excess`](../../Statement/AgreementTrace.lean#L28-L159), [`mask_transcript`](../../Statement/AgreementMask.lean#L33) |
| Two observations in Section 4 | [`Agreement.BinarySampleResults`](../../Statement/CostObstruction.lean#L121-L159) | [`Agreement.obstruction`](../../Statement/AgreementObstruction.lean#L32), [`risk_trace`, `precision_failure`](../../Statement/AgreementRisk.lean#L51-L83), [`polynomial_failure`](../../Statement/AgreementBudget.lean#L63) |
| Proposition 4 | Absolute scope | [`Agreement.risk_tail`, `uniform_trace`](../../Statement/AgreementTail.lean#L21-L71), [`common_guarantee`](../../Statement/AgreementCoarse.lean#L88), [`difficult_of_field`](../../Statement/AgreementPaths.lean#L44) |
| (9), (12) | [`Mask.TailResults`](../../Statement/CostObstruction.lean#L167-L187) | [`Mask.tail_estimates`](../../Statement/MaskTailResult.lean#L18), [`surviving_pairs`, `moment_geometric`](../../Statement/MaskPairs.lean#L109-L140), [`off_pair_bounds`](../../Statement/MaskTail.lean#L101), [`normalized_remainder`](../../Statement/MaskNormalized.lean#L76) |
| Proposition 5, separation | Relative scope | [`Mask.relative_risk`, `relative_trace`, `misses_relative`](../../Statement/MaskRelative.lean#L60-L119) |

The mathematical argument uses no numerical evidence. See the [independent review](../attempts/A11_cost_02.md) and [attempt record](../attempts/W10_cost_01.md) for reproduction and validation status.
