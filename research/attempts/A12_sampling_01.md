# Independent audit of the finite pair sampler

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [T13](T13_coord_10.md) · [T14](T14_convolution_01.md) · [T15](T15_pushforward_01.md) · [T16](T16_coord_11.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A12_sampling_01 / A12 |
| Agent and date claimed | sampling, 2026-12-21 |
| Starting revision | `a12a031`, claim published at `f730798` |
| Question | Check the one-draw queries, path errors, exact tilted sampling identities, uniform objective error and final transfer. Challenge accuracy, complexity and zero cases independently. |
| Dependencies | [F1](F1_formal_01.md), [X2](X2_coord_02.md), [C1](C1_cert_01.md), [P1](P1_coord_01.md) have replay records. [A10](A10_online_01.md) reviewed [T11](T11_coord_07.md) and [T12](T12_coord_09.md). The coordinator handles all kernel checks. |

## Claims and history

| ID | Scope | Label | Verdict |
| --- | --- | --- | --- |
| A12-P | For any finite law with $C$ slots, a fixed prefix reply function with exact endpoints and uniform absolute error $\delta\ge0$ gives a probability law with $\ell^1$ error at most $6C\delta$. Its $n$-fold means of tests bounded in absolute value by $B$ have error at most $6nC\delta B$. | sketch | Correct, with slack. The shifted law need not be dyadic. |
| A12-F | Every frozen experiment and every ordering of the $C=(d+2)^M$ joint digits admit the T15 path identity for any real-valued test of the rounded products. For $\beta\in[0,1]$ the stated box controls every slot. | sketch | No objection. |
| A12-S | Under the T14 encoding, nonnegative masses, $t\ge0$ and $\beta\ge0$, the backward procedure on positive terminal mass gives the product law tilted by the minimum. The paired application uses $t=M$, $\beta\in[0,1]$ and ordered digits for distinct pairs. | sketch | The identities and state counts agree with the algorithm. |
| A12-E | The ordered-pair mass and every unnormalized objective differ from their common rounded reference by at most $6nCM^{n+2}\delta$. With the scale, grid, precision and successful online estimate specified below, T16 transfers this to an approved output. | sketch | Conditional on the stated inputs and event. |
| A12-C | With a zero flag or a positive-scale promise, fixed finite-precision prefix access and fresh random bits, the implementation below has polynomial overhead in $n,M,b,1/\xi$ and input lengths at fixed prescribed accuracy $1/Q=\Theta(M^{-3})$. | sketch | Informal cost accounting, excluding the cost of the oracle itself. |

| 2026-12-21 revision | Challenge | Result |
| --- | --- | --- |
| `f730798` | Adversarial nonmonotone replies and artificial mass on impossible slots | Shift restores monotonicity. Dyadic input alone does not imply dyadic output. Reported to coordinator. |
| `35ffa88`, `a12a031` | Repeated levels, null sets, dropped symbols, impossible states, truncated subtraction and zero normalizers | Finite pushforward is exact. Only positive denominators are used for sampling. |
| `b298541`, `c6f644a`, `2908eb5`, `06d080c` | Distinct orderings, asymmetric oracle errors, normalizing too early, support size, optimization over all weights | Apply the common-law identity before normalization and compare unnormalized quantities. No density lower bound is needed per pair. |
| `a514034` | Repeated adaptive updates, coincident decoded vectors and exact endpoints | The vector law suffices for the stated recursion. The bad-output event is contained in the interval failure event. |

## Independent derivation

### A12-P. Perturb once, before conditioning

Let $p_i$ be the true probabilities, $F(j)=\sum_{i<j}p_i$, $a_j=F(j)+e_j$, where $|e_j|\le\delta$ for $0\le j\le C$ and $e_0=e_C=0$. Intermediate replies may lie outside $[0,1]$. The corrected endpoint is $(a_j+2j\delta)/D$ for $D=1+2C\delta$. Its increments satisfy
$$
q_i=\frac{p_i+s_i}{D},\qquad s_i=2\delta+e_{i+1}-e_i\in[0,4\delta],\qquad \sum_i s_i=D-1 .
$$
Consequently $q$ is a probability and $q^{\otimes n}$ contains $p^{\otimes n}/D^n$ as a submeasure. The remainder has mass $1-D^{-n}$. This gives the independent bound
$$
|\mathbb E_{q^n}f-\mathbb E_{p^n}f|\le 2B(1-D^{-n})\le 4nC\delta B
$$
for every signed test $|f|\le B$, including $n=0$ and $\delta=0$. For the last step sum a geometric series. The Lean proof uses a per-slot bound $4\delta+2C\delta p_i$ and a coordinate telescoping argument. These give the claimed constant six. In particular the factor $C$ belongs in the precision calculation. For $p=(1/2,0,1/2)$, errors $+\delta,-\delta$ at indices 1 and 2 would give a negative middle increment without the shift.

With $\delta=2^{-s}$ and replies on that grid, the denominator is $D_0=2^s+2C$. At $C=2,s=3,p=(0,1)$ even exact replies yield $q_0=1/6$. Use rational sampling. If dyadic output is desired, one can instead choose $R=2^s-2C>0$ and use $\delta=1/R$ with replies on the $1/R$ grid, revisiting the precision inequality. The source statement concerns real probabilities. For either grid, request absolute oracle error at most half a tick and round to the nearest tick deterministically, imposing endpoints 0 and 1. A fixed answer function independent of all sampling randomness suffices. Merely caching first answers chosen adaptively in response to the optimizer's history does not supply such a function.

### A12-F. One observation determines the digit vector

Take $\mu=M^{-1}\sum_iR_i$. For $d\in\mathbb N$, code $k+1$ means $M\beta^k$ for $0\le k\le d$. Code zero always decodes to zero. The encoder scans from $k=0$ for the first level no larger than the density, falling back to zero. Each decision uses a measurable comparison, including equality. This agrees with the grid recursion for every real $\beta$. The box assertions need $0\le\beta\le1$. A zero **value** can have a positive code at $\beta=0$ and several codes can represent the same value at $\beta=1$. The encoder remains deterministic. The density cap needed to compare the grid to the original integrand need only hold $\mu$-almost everywhere. The decoder box is unconditional on the slot.

For a bijection from slots to tuples let $g$ be the resulting measurable one-draw index. The prefix is exactly $\mu\{x:g(x)<j\}$. The fiber of any length-$n$ index path is a rectangle of $\mu^n$-mass $\prod_\ell\mu\{g=x_\ell\}$. Summing over this finite partition gives the pushforward formula without any global measurability assumption on the test of the vector. Thus changing the ordering leaves every exact decoded mean invariant. A12-P applies to a test bounded throughout $[0,M^n]^M$, including slots with zero true probability.

### A12-S. Backward simulation and the pool

Fix an ordered pair $i\ne j$, and write $a=d+2$. Make the two digits most significant, in that order. For exponents $k=(k_1,k_2)\in[0,d]^2$ the matching indices form the half-open block starting at
$$
a^{M-2}\big(a(k_1+1)+k_2+1\big)
$$
of length $a^{M-2}$. This follows by division with remainder, including $M=2$ when the block has one index. The Lean `order` uses `i.succAbove` for the second coordinate among the remaining ones. Both the grouped probability $m_k$ and the within-block prefix are endpoint differences. Divide the latter by $m_k$ only on a positive block. The sum of the $m_k$ can be less than one, since a zero code in either coordinate drops the letter. Renormalizing these probabilities before convolution would lose the pair's survival probability.

The forward mass $T_r(s)$ is the coefficient at exponent $s$ of $(\sum_k m_k X^{k_1}Y^{k_2})^r$. It vanishes outside $[0,rd]^2$ and starts with unit mass at $(0,0)$. Underflow in $s-k$ must give zero, as implemented by `source`. For a positive $T_r(s)$ pick $k$ with mass $m_kT_{r-1}(s-k)/T_r(s)$ and then a matching letter $u$ with mass $q_u/m_k$. Summing confirms both normalizations. A positive choice reaches a positive predecessor and uses only positive denominators. For any complete compatible path the transition factors telescope to $\prod_\ell q_{u_\ell}/T_n(s)$. Incompatible paths have probability zero. If $T_n(s)=0$ the unconditional mass identity holds with both sides zero. No conditional law there is required.

Choose $s$ proportionally to $T_n(s)t^n\min(\beta^{s_1},\beta^{s_2})$. The two coordinate products are $t^n\beta^{s_1},t^n\beta^{s_2}$ respectively. Discarded paths have a zero minimum. This proves the tilt identity for arbitrary path tests. For a zero total every terminal contribution vanishes by nonnegativity. The Lean convention of division by zero assigns a zero functional in this case.

For the application take $t=M$. Use zero weight on the diagonal, half the terminal total for each ordered off-diagonal pair, and normalize by the sum $A'$ only when positive. This counts each unordered pair once on the reference law. The two approximated orientations can have **different** totals. Their unnormalized contributions must both be retained. The conceptual index set for T11 consists of $M^2 C^n$ pair and path atoms. Equivalently the pooled law of the decoded vector is characterized by expectation of every real test. Consequently the finite online recursion can be driven by the decoded vector whenever its gain map depends on the index through that vector. A general index-sensitive oracle would need the corresponding path or a separate argument. The practical gain computation in [T10](T10_coord_06.md) uses only the vector and the current weight.

### A12-E. Transfer to a successful output

Use $H(z)=\sum_{i<j}\min(z_i,z_j)$, $G_w(z)=\sum_i w_i z_i-\|wz\|_{M+2}$ with componentwise multiplication, and $h_w=G_w/H$ set to zero at $H=0$. The [T9](T9_coord_05.md) bound $0\le G_w\le H$ follows by keeping the coordinate of largest **unweighted** entry inside the norm and bounding the other weights by one. This holds at boundary weights. For the rounded vector write $I$ for its true expectation functional and $Y=I(H), Z_w=I(G_w)$. Define $\tau_{ij}(z)=\min(z_i,z_j)/2$ off the diagonal and zero on it.

With separate corrected laws and product decoders for each pair let $P(f)$ be the sum of the path means of $\tau_{ij} f$. Each exact path law recovers $I(\tau_{ij}f)$ by A12-F. For $0\le f\le1$ on the box, each test has absolute bound $M^n$. A12-P and a sum of $M^2$ absolute errors give
$$
|P(f)-I(Hf)|\le R_0,\qquad R_0=6nCM^{n+2}\delta .
$$
Take $f=1,h_w$ to get $|A'-Y|\le R_0$ and $|P(h_w)-Z_w|\le R_0$ for $A'=P(1)$. No independence or matching across pairs is required. The T16 types quantify over all pairs. The unqueried diagonal can be filled with the true CDF for the existence proof. If $A'>0$, each atom has weight $\prod_\ell q_{ij}(x_\ell)\tau_{ij}(z_{ij}(x))/A'$. Summing one gives one and summing $h_w$ gives $F(w)=P(h_w)/A'$. This verifies `ProposalLaw` including its normalization order.

Write $r=e_n^\star$, $A$ for the true total product overlap, $T_w=1-\mathrm{powerIntegral}(w)$ at order $M+2$ under $\mu$, and $T=\sup_w T_w$, the Fourier score. Assume one distinct pair has single-draw overlap at least $2^{-b}$, $b\in\mathbb N$, whence $0<L=2^{-bn}\le A$ by integrating the product of minima. One sufficient setting is
$$
Q\in\mathbb N,\quad Q\ge440 M^3,\quad \eta=1/Q,\quad J=nQ,\quad
\beta=J/(J+1),\quad d=J\left\lceil\log_2(M^{n+2}Q/L)\right\rceil,\quad
s=\left\lceil\log_2(6nCM^{n+2}Q/L)\right\rceil,\quad\delta=2^{-s}.
$$
Here $1-\beta^n\le n/J=\eta$, $\beta^J\le1/2$, $M^{n+2}\beta^d\le\eta L$ and $R_0\le\eta L$. By [T12-I](T12_coord_09.md) and $0\le T_w\le A$,
$$
0\le A-Y\le2\eta A,\qquad 0\le T_w-Z_w\le2\eta A .
$$
Hence $|A'-A|\le3\eta A$ and $|A'F(w)-T_w|\le3\eta A$. These last two error estimates only use $1-\eta\le\beta^n\le1$, $R_0,M^{n+2}\beta^d\le\eta A$ and the integrated inequalities. They hold throughout the source's range $0\le\eta\le1/8$. In particular $5A/8\le A'\le9A/8$ and $A'>0$. Even the abstract comparison in `compare_error` needs only $T_w\le A$, since $(1-\beta^n)T_w\le(1-\beta^n)A$. At zero true overlap the risk is zero by C1. Return zero directly. For instance, two disjoint point masses at $n=1$ with $d=0$ give digit tuples $(1,0),(0,1)$ yet even exact CDF replies with positive shift add mass to $(1,1)$. The corrected total cannot be used as a zero test.

The type of `online_approved` uses variable `A` for $A'$ and permits the looser discrepancy $10\eta A$. Since $F\le1$ and the domain is nonempty, the two pointwise inequalities imply $|A'\sup F-T|\le10\eta A$ by taking suprema, without attainment. On a successful estimate $z\in[\sup F-6\eta,\sup F+2\eta]$ we obtain $|A'z-T|\le22\eta A$. Therefore
$$
y=\max(0,A'z-44\eta A'),\qquad 0\le T-y\le110\eta A\le r/(4M).
$$
The last inequality uses $A\le M(M-1)r$. This supplies the actual Fourier witness in `Approved`. Its existential type alone would allow a different witness for the same risk and mixture. By [P1](P1_coord_01.md), $y$ satisfies the finite comparison and $1-y\le3(1-r)$.

For the T16 recursion compare the bad-output indicator to that of leaving the **closed** interval $[N(\sup F-6\eta),N(\sup F+2\eta)]$ for the accumulated dot products. At zero remaining steps the first indicator is bounded by the second because dividing by $N>0$ gives exactly the successful interval. For a positive number of remaining steps use the law identity on the continuation function of the vector and average the induction inequality with nonnegative atom weights. The argument works even at either interval endpoint and for multiple atoms decoding to one vector. This is the direction of `run_bound` used in `online_risk`. For this theorem the gain $G(w,z)$ must be nonnegative for all real $z$ (one can extend by zero outside the nonnegative orthant). For all nonnegative $z$ it must be at most $M/\eta$ and within $\eta$ in every coordinate of the smoothed pulled gain. The horizon requires $N\ge1$ and $N\eta^3/M\ge\log M$. Under these hypotheses the ideal recursion's probability of failing the three `good` conditions is bounded by $2/(N\eta^2)$.

## Tightness, limitations and recovery

Fix one arbitrary array indexed by $(n,M)$. Use it for all positive rates on each grid, omitting the initial invalid linear cells. Let $B_*$ denote the full optimized mixture. The conditional statements about $y$ require the success event for that cell or eventually for limits.

| Test | $B_*$ versus $r$ | A12-E output |
| --- | --- | --- |
| Finite | $1-\sqrt{1-r}\le B_*\le r$ by F1 | Same sandwich. Directly $1-\sqrt{1-B_*}\le y\le1-(1-B_*)^2$. |
| Error exponents | Both lower and upper limits match $r$ on each of the exponential and linear grids | Same on each grid since $r/2\le y\le r$ with simultaneous zeros |
| Success exponents | Both limits can lose a factor of two on the exponential grid by [I3](I3_formal_02.md). Both vanish on the linear grid. | Both limits match $r$'s success exponents on the exponential grid by the factor three bound. Both vanish on the linear grid by $1-r\ge1/M$. |
| Limits zero and one | Both rate sets and their boundary memberships agree with those of $r$ separately under each growth law | Same conclusion under either growth law by the finite sandwich |

For either finite target, approval gives $y\le r\le2y-y^2$. At tolerance $\varepsilon\in(0,1)$ reliability requires $y\le\varepsilon$ and follows from $y\le1-\sqrt{1-\varepsilon}$. Error at least $1-\varepsilon$ requires $y\ge1-\sqrt{\varepsilon}$ and follows from $y\ge1-\varepsilon$. These are pointwise set inclusions with no assertion of monotonicity or exact boundary decisions. On a common probability space allocate failure at most $\xi/[n(n+1)M(M+1)]$ to cell $(n,M)$ for simultaneous validity across the countable array with probability at least $1-\xi$. The sum of tail probabilities tends to zero, giving almost sure eventual validity simultaneously along every rate. This allocation makes inverse cell budgets grow polynomially in $n,M,1/\xi$.

These conclusions do not certify a particular random run. There is no general impossibility claim here. A zero flag, or a lower promise on nonzero overlaps plus sufficiently accurate queries to distinguish the cases, remains separate from fixed additive query access. The shift's artificial support and the size of a direct table only rule out the corresponding shortcuts.

## A12-C. Cost audit

Count a prefix probability under $\mu$ of a **joint** predicate on one observation as one query. If only the component laws can integrate these predicates, use $M$ calls and average them to the same absolute tolerance before rounding. Local density access, comparisons at atoms exactly on grid boundaries and the cost of computing certified integrals depend on the law representation. Prefix indices require $H_0=1+\lceil\log_2 C\rceil$ bits. A radix predicate uses $O(M\log(d+2))$ comparisons with precomputed thresholds. An arbitrary bijection as allowed by T15 need not admit this cost. With a zero flag one can search progressively for a positive overlap scale in $O(M^2(b+1))$ overlap calls under $\mu$ by increasing precision one bit per round. Stop when a certified lower endpoint exceeds the error width, round down to a power of two and use its exponent for $b$. Without a promise on the positive scale there is no bound on $b$ in terms of $n,M$ alone.

Put $D_1=d+1$, $S=nd+1$. Each pair retains $D_1^2$ increments and the $n+1$ forward layers fit in $(n+1)S^2$ entries. Two queries per retained block suffice to cache its endpoints. Within a chosen positive block, sample a uniform integer from zero up to its numerator exclusive, then find the first within-block cumulative numerator **strictly greater** than that integer. This skips every zero-mass slot. Binary search uses at most $\lceil\log_2(a^{M-2})\rceil$ new prefixes per letter. Only one backward branch is visited per letter. Choose the pair, the endpoint, and at most $2n$ further integers. Query and work estimates include no enumeration of $C$ or $C^n$. The finite sums in the definitions are semantic. Directly expanding them would cost at least $M^2 C^n$ terms for one proposal evaluation.

For a rational cell budget $0<\xi<1$, take
$$
N=\max\left(MQ^3\lceil\log_2 M\rceil,\left\lceil4Q^2/\xi\right\rceil\right),
\qquad q=\left\lceil\log_2(2(2n+2)N/\xi)\right\rceil .
$$
Use [T11-F](T11_coord_07.md) with $N$ fresh proposals, smoothing $\eta$, step $\eta^2/M$ and its fixed per-vector gain tolerance, giving failure probability at most $2Q^2/N\le\xi/2$. To draw uniformly below a positive integer $V$ use batches of $\lceil\log_2 V\rceil$ independent bits until the integer is below $V$. A cap of $q$ trials per choice adds failure at most $(2n+2)N2^{-q}\le\xi/2$. This follows by coupling to the uncapped process up to the first cap. Conditioning all draws on never hitting a cap could bias their joint law.

Forward layer $j$ has denominator $D_0^j$ and mass at most one. Unnormalized terminal weights across orientations use common denominator $2D_0^n(J+1)^{nd}$ with total at most $M^{n+2}$. A sufficient word length is
$$
W=O\left(1+n(s+H_0+\log M+d\log(J+1))+\ell_\xi\right)
$$
where $\ell_\xi$ counts the budget's bit length. This also covers raw integer selection thresholds and indices. Precompute powers through $nd$ by repeated multiplication. With schoolbook arithmetic the sampler including capped integer draws uses at most
$$
O\left(W^2\{M^2(n+1)S^2D_1^2+N[M^2+S^2+n(D_1^2+M+H_0+q)]\}\right)
$$
bit operations and $O(W[M^2(n+1)S^2+M+H_0])$ bits of working memory. Prefix predicates are transmitted by the indices and parameters, with one common grid and the specified digit ordering. Any oracle-specific preparation and execution cost must be added.

Outside the sampler [A10-C](A10_online_01.md) supplies an explicit optimizer bound with $L_{\rm in}=O(MW+\ell_\xi)$ bits of input per update. For clarity, with $p=M+2$, $h=1+\lceil\log_2(2MQ^3+1)\rceil$ and $U=O(p^2(L_{\rm in}+Nh)+N^2h)$, add $O(N(L_{\rm in}+M^2+Mph)U^2)$ bit operations and $O((L_{\rm in}+M+N)U)$ bits of memory. Integer tick rounding at $1/(2Q)$ bounds gain error by $\eta/2$. The multiplier in unnormalized integer weights is $2MQ^3+k$ for tick $k$. Keeping the estimate as an exact unreduced rational costs the $N^2 h$ term. These estimates concern a proposed implementation and are outside the reviewed Lean types.

For $Q=\Theta(M^3)$ satisfying A12-E, put $m=e^{n\gamma}$ and $l=n\gamma$. Let $d_x,H_x,S_x,N_x$ denote the corresponding parameters with $M=\lceil x\rceil$. The entries are upper bounds up to constants for fixed $\gamma>0$, eventually.

| Quantity | General | Exponential | Linear |
| --- | --- | --- | --- |
| Depth | $n^2M^3(b+\log M)$ | $n^2m^3(b+n\gamma)$ | $n^2l^3(b+\log l)$ |
| Prefix precision | $H_0+n(b+\log M)+\log(2n)$ | $H_m+n(b+n\gamma)+\log(2n)$ | $H_l+n(b+\log l)+\log(2n)$ |
| Online steps | $M^{10}\log(2M)+M^6/\xi$ | $m^{10}\log(2m)+m^6/\xi$ | $l^{10}\log(2l)+l^6/\xi$ |
| Prefix calls at that precision | $M^2 D_1^2+NnH_0$ | $m^2(d_m+1)^2+N_m nH_m$ | $l^2(d_l+1)^2+N_l nH_l$ |
| Stored table entries | $M^2(n+1)S^2$ | $m^2(n+1)S_m^2$ | $l^2(n+1)S_l^2$ |
| Free parameters and constraints | $M$ weights, $M$ nonnegativities and one sum equality | $\lceil m\rceil$ weights and $\lceil m\rceil+1$ constraints | $\lceil l\rceil$ weights and $\lceil l\rceil+1$ constraints |
| Work and memory outside oracle | Polynomial in $n,M,b,1/\xi,\ell_\xi$ as above | $\exp(O(n\gamma))$ times a polynomial in $n,b,1/\xi,\ell_\xi$ | Polynomial in $n,b,1/\xi,\ell_\xi$ |

The sampling tables grow with $n$ at fixed $M$. [X2](X2_coord_02.md) is the analytical comparator. The sampling calculation is a randomized evaluation argument conditional on access and precision.

## Comparison with primary sources

* [Kontorovich, Lemma 2.2, p. 619 and Corollary 4.1, p. 632](https://www.cs.bgu.ac.il/~karyeh/mark-conc2.pdf#page=7) establishes the total variation product bound $1-\prod_i(1-\mathrm{TV}_i)$. Together with $\mathrm{TV}\le1-D^{-1}$ from the shifted increments, it also gives A12-P's stronger estimate. The shift itself is a separate calculation.
* [Heng, Jacob and Ju, Appendix A, equations (8)–(11)](https://arxiv.org/pdf/2012.03103#page=9) compute a sum table and conditional sampling probabilities for Bernoulli increments. This is the scalar fixed-total case of the conditioning argument. T14 uses paired exponents, dropped letters, a random tilted endpoint and conditional decoding inside a block.
* [Bhattacharyya et al., Theorem 5 and §5, Definition 7](https://arxiv.org/pdf/2502.10527#page=4) give a deterministic approximation scheme for the similarity of two product laws specified by components and use conditional means in likelihood-ratio bins. T15's exact finite pushforward is elementary. The common density grid in T12–16 retains the whole vector through a one-observation prefix oracle. The binary result does not establish the pooled objective or the cost of that oracle.
* [Cesa-Bianchi, Mansour and Stoltz, Lemma 2 and equations (6)–(7)](https://arxiv.org/pdf/math/0602629#page=8) bound the cumulative reward of the product update by comparison with any fixed action. With learning rate $\eta^2/M$, nonnegative gains bounded by $M/\eta$ and the comparator averaged over the simplex, the quadratic penalty loses at most an $\eta$ fraction of comparator reward. The T11 fresh-draw error analysis and the T16 transfer still require their own arguments.

No priority claim is made.

## Independent exact checks

These diagnostics are separate from the proof targets. The first loop exhausts the 165 laws with four slots on the $1/8$ grid, all $3^3$ indicated perturbations, and $n=0,1,2,3$. It checks the full $\ell^1$ discrepancy, which equals the largest signed test discrepancy for unit bound. Output gives the instance count and the number of raw CDFs with a strict decrease.

The second loop uses $M=3,d=2,n=2$ with a uniform mean on eight atoms. Each row of the integer density table sums to 12 and each column to 32. After dividing by four these are admissible mean-law densities. All six ordered pairs, all $64^2$ letter paths per pair and $\beta=0,1/2,1$ are tested. The verifier computes forward integer tables and enumerates backward draws, comparing the induced weights with direct multiplication, including incompatible paths. It compares decoded distributions with direct observation tuples and tests the normalized deficit at $w=(0,1/3,2/3)$. The coordinates `z` are 16 times the product densities. Homogeneity cancels this scale in the score. Integer fifth-root bracketing bounds its overestimate by $1/(3\cdot2^{24})$, and both pooled masses are bounded by $3\cdot9=27$. The last rows give $\beta$, positivity of each rationally approximated objective before and after prefix correction, and a strict upper bound on their true absolute discrepancy in millionths. Artificially positive weights are visible at the extreme grid settings. No positive-overlap accuracy premise is asserted for those settings.

The final check isolates the repeated-draw recursion at $M=2,n=1,d=1,\beta=1/2$ with true letter index 8 (both densities one), distinct perturbations of size at most $1/16$ per orientation and denominator 34. It uses two states indexed by Boolean values, a cost dependent on the current state, and three independent draws. The comparison counts the event that the total exceeds four, bounded by the probability of exiting $[4,4]$. The output shows the number of positive atoms, the number of distinct vectors, that event probability and the boundary mass. This tests the generic recursion only.

```sh
python3 - <<'PY'
from fractions import Fraction as R
from itertools import product, accumulate, pairwise
from math import prod
cnt = neg = 0
for p in product(range(9),repeat=4):
    if sum(p)!=8: continue
    for e in product([-1,0,1],repeat=3):
        a = [s+t for s,t in zip(accumulate(p,initial=0),(0,*e,0))]
        neg += any(x>y for x,y in pairwise(a))
        q = [y-x+2 for x,y in pairwise(a)]
        assert min(q)>=0 and sum(q)==16
        for n in range(4):
            l1 = sum(abs(prod(q[i] for i in x)-2**n*prod(p[i] for i in x))
                     for x in product(range(4),repeat=n))
            assert R(l1,16**n) <= 2*(1-R(1,2)**n) <= 6*n*4*R(1,8)
        cnt += 1
print(cnt,neg)

from collections import Counter
from fractions import Fraction as R
from itertools import product, permutations, accumulate, pairwise
from math import prod
# Densities multiplied by four. The mean is uniform on eight letters.
X = sorted(set(permutations([12,0,0])) | set(permutations([6,3,3]))) + [(4,4,4)]*2
assert len(X)==8 and all(sum(c)==32 for c in zip(*X))
D = 2**20
W = D+128
def times(x,y): return tuple(a*b for a,b in zip(x,y))
from functools import cache
@cache
def score(z):
    H = sum(min(z[i],z[j]) for i,j in [(0,1),(1,2),(2,0)])
    if not H: return R(0)
    x,y,U = z[1],2*z[2],2**24
    t = U**5*(x**5+y**5)
    lo,hi = 0,U*(x+y)+1
    while hi-lo>1:
        k = (hi+lo)//2
        if k**5<=t: lo=k
        else: hi=k
    assert lo**5<=t<hi**5
    a = R(U*(x+y)-lo,3*U*H)
    assert 0<=a<=1
    return a
for b in [R(0),R(1,2),R(1)]:
    levels = [int(12*b**k) for k in range(3)]+[0]
    def grid(x): return tuple(next(a for a in levels if a<=t) for t in x)
    base = Counter(times(grid(x),grid(y)) for x,y in product(X,repeat=2))
    exact = approx = 0
    for u,v,h in permutations(range(3)):
        code = sorted(product(range(4),repeat=3), key=lambda c:(c[u],c[v],c[h]))
        vec = [tuple(levels[i-1] for i in c) for c in code]
        P = Counter(tuple(levels.index(t)+1 if t or b==0 else 0 for t in grid(x))
                    for x in X)
        true = Counter()
        for i,j in product(range(64),repeat=2):
            true[times(vec[i],vec[j])] += P[code[i]]*P[code[j]]
        assert true==base
        a = list(accumulate((P[c]*(D//8) for c in code),initial=0))
        for i in range(1,64): a[i] += ((i+u+2*v)%3)-1
        e = [s+2*j for j,s in enumerate(a)]
        q = [y-x for x,y in pairwise(e)]
        assert min(q)>=0 and sum(q)==W
        bins = list(product(range(3),repeat=2))
        def left(k): return 4*(4*(k[0]+1)+(k[1]+1))
        m = {k:e[left(k)+4]-e[left(k)] for k in bins}
        T = [Counter({(0,0):1})]
        for _ in range(2):
            layer = Counter()
            for k,s in product(bins,T[-1]):
                layer[k[0]+s[0],k[1]+s[1]] += m[k]*T[-1][s]
            T.append(layer)
        def back(n,s):
            if not n:
                assert s==(0,0)
                yield (),R(1)
                return
            for k in bins:
                t = (s[0]-k[0],s[1]-k[1])
                if m[k]*T[n-1][t]==0: continue
                jump = R(m[k]*T[n-1][t],T[n][s])
                for i in range(left(k),left(k)+4):
                    if q[i]:
                        for x,r in back(n-1,t):
                            yield (i,)+x,jump*R(q[i],m[k])*r
        induced = Counter()
        for s,t in T[2].items():
            if t==0: continue
            law = dict(back(2,s))
            assert sum(law.values())==1
            for x,r in law.items(): induced[x] += r*t*144*b**max(s)
        for i,j in product(range(64),repeat=2):
            z = times(vec[i],vec[j])
            assert induced[i,j]==q[i]*q[j]*min(z[u],z[v])
            approx += induced[i,j]*score(z)/(32*W**2)
        exact += sum(base[z]*min(z[u],z[v])*score(z) for z in base)/(32*64)
    # Both scores are rounded upwards by <=1/(3U). Each mass <=27.
    err = abs(approx-exact)+R(2*27,3*2**24)
    assert err <= R(6*2*64*3**4,D)
    print(b,exact>0,approx>0,1+int(10**6*err))

from collections import Counter
from fractions import Fraction as R
from itertools import product
atoms = []
for perm,errors in [(False,[1,-1]*4),(True,[-1,0,1,0]*2)]:
    endpoints = [0]+[2*j+errors[j-1] for j in range(1,9)]+[34]
    for j,(a,b) in enumerate(product([0,2,1],repeat=2)):
        weight = (endpoints[j+1]-endpoints[j])*min(a,b)
        if weight: atoms.append((weight,(b,a) if perm else (a,b)))
mass = sum(k for k,z in atoms)
pool = Counter()
for k,z in atoms: pool[z] += R(k,mass)
def nested(n,w,y):
    if not n: return R(y>4)
    return sum(p*nested(n-1,z[0]>z[1],y+z[w]) for z,p in pool.items())
total = Counter()
for path in product(atoms,repeat=3):
    p,w,y = R(1),False,0
    for k,z in path:
        p,w,y = p*R(k,mass),z[0]>z[1],y+z[w]
    total[y] += p
expected = sum(p for y,p in total.items() if y>4)
assert 0 < expected == nested(3,False,0) <= sum(total[y] for y in (3,5,6)) <= 1
print(len(atoms),len(pool),expected,total[4])
PY
```

Python 3.14.10, exit 0.

```text
4455 1730
0 False True 2
1/2 True True 15
1 False True 2
6 4 16013/132651 17546/44217
```

## Formal verification

I reviewed source types and proofs. The coordinator owns compilation, axiom audits and kernel replays. For each row the command is `bash scripts/verify.sh theorem Statement.X MinimaxTesting.Y` with the indicated substitutions and [pinned tools](../ENVIRONMENT.md). All kernel results, axiom lists, logs and exit statuses for these new claims were pending at review. The T14 joint row includes its cited constituent types.

| Claim | Exact type | Source | X | Y |
| --- | --- | --- | --- | --- |
| A12-P | [Mass error](../../Statement/PrefixLaw.lean#L73-L75) | `f730798` | PrefixLaw | Prefix.law_error |
| A12-P | [Path error](../../Statement/PrefixProduct.lean#L72-L75) | `f730798` | PrefixProduct | Prefix.prefix_error |
| A12-F | [Finite pushforward](../../Statement/Pushforward.lean#L109-L127) | `35ffa88` | Pushforward | Prefix.pushforward |
| A12-S | [Backward identity](../../Statement/ConvolutionBackward.lean#L91-L94) | `35ffa88` | ConvolutionBackward | Convolution.backward_mass |
| A12-S | [Corrected interval](../../Statement/ConvolutionPrefix.lean#L51-L59) | `a12a031` | ConvolutionPrefix | Convolution.interval_queries |
| A12-S | [Tilted law](../../Statement/ConvolutionTilt.lean#L133-L137) | `a12a031` | ConvolutionTilt | Convolution.sample_eq |
| A12-S | [Ordered bins](../../Statement/ConvolutionPair.lean#L94-L95) | `2908eb5` | ConvolutionPair | Convolution.exists_ordered |
| A12-S | [Pooled law](../../Statement/ConvolutionProposal.lean#L68-L72) | `2908eb5` | ConvolutionProposal | Convolution.pooled_law |
| A12-S | [Joint target](../../Statement/ConvolutionResult.lean#L10-L62) | `2908eb5` | ConvolutionResult | Convolution.convolution |
| A12-E | [Functional error](../../Statement/PairEstimate.lean#L51-L59) | `b298541` | PairEstimate | Prefix.Proposal.evaluate_error |
| A12-E | [Rounded comparison](../../Statement/RoundedProposal.lean#L59-L64) | `c6f644a` | RoundedProposal | Prefix.pair_control |
| A12-E | [Normalized expectations](../../Statement/ProposalLaw.lean#L42-L43) | `c6f644a` | ProposalLaw | Prefix.Proposal.expectation |
| A12-E | [Normalized objective](../../Statement/ProposalLaw.lean#L48-L49) | `c6f644a` | ProposalLaw | Prefix.Proposal.normalized_value |
| A12-E | [Scalar comparison](../../Statement/ProposalError.lean#L12-L17) | `06d080c` | ProposalError | Prefix.compare_error |
| A12-E | [Uniform bias](../../Statement/ProposalError.lean#L31-L38) | `06d080c` | ProposalError | Prefix.proposal_error |
| A12-E | [Transfer of suprema](../../Statement/OnlineTransfer.lean#L12-L14) | `3cad975` | OnlineTransfer | optimized_difference |
| A12-E | [Conditional approval](../../Statement/OnlineTransfer.lean#L40-L48) | `3cad975` | OnlineTransfer | Experiment.online_approved |
| A12-E | [Event comparison](../../Statement/RepeatedSampling.lean#L22-L28) | `a514034` | RepeatedSampling | Prefix.run_bound |
| A12-E | [Law of each vector](../../Statement/RepeatedSampling.lean#L46-L49) | `a514034` | RepeatedSampling | Prefix.drawPair_law |
| A12-E | [Failure bound](../../Statement/SamplingRisk.lean#L18-L34) | `a514034` | SamplingRisk | Prefix.online_risk |

## Outcome

No mathematical objection to the reviewed conditional statements. Correct the T13 description of dyadic outputs as above, retain the separate zero branch, and use independent random bits with a fixed prefix oracle. Keep arithmetic and randomized implementation claims distinct from the mathematical identities. At `a514034` the components are ready to be combined. The coordinator can proceed with [T16](T16_coord_11.md) by instantiating the law, mass and error hypotheses from approximate prefixes and arranging joint verification. The gain implementation [T17](T17_gain_01.md), the executable algorithm, deterministic evaluation and the cost or availability of the observation oracle remain separate questions. This review makes no closure recommendation for the main problem.
