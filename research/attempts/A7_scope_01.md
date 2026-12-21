# A7 · Independent scope and derivation audit

[Shared board](../BOARD.md) · [Research brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A7_scope_01, A7 |
| Agent and date claimed | scope_audit, 2026-12-21 |
| Starting revision | `c0917dd` |
| Exact question and method | Audit L2 at `e2f169d` and follow-ups, R2 at `b8d20b3`, the combined RateAndOracle type and T9 if ready. Reconstruct proofs, challenge scopes and dependencies, compare primary literature, independently check calculations. |
| Dependencies and their verification status | Frozen experiment. R2, L2 and T9 pending at claim. Existing formal results subject to the specific declarations and replay logs on the [board](../BOARD.md). |

## Claims and attempt history

Claim published at `d8aa9a5`. All mathematical conclusions here are **sketch** pending the stated verification requirements. This is an independent check of arguments and declaration types. No claim of priority.

| ID | 2026-12-21 sources | Review and first limitation |
| --- | --- | --- |
| A7-H/C | [L2](L2_lit_01.md), `e2f169d` | Exact positive correction and two-word separation survive the checks below. Small discrepancy alone does not imply identical exact answers. |
| A7-S/D | Same | Translation gives the asserted score and risk. The gap excludes the P1 precision in this model. It gives no discrepancy in the four tests. |
| A7-R/B | L2 extension, `9ce2a7c` | The relative tolerance depends on the polynomial degree. B concerns binomial factorial moments and limits this specific route. |
| A7-F | [R2](R2_boundary_01.md), `b8d20b3` | The same array serves both regimes, with eventual agreement for each fixed rate. Uniform onset across rates fails. |
| A7-O | [Combined type](../../Statement/RateAndOracle.lean), `4a2bb88` | Both R2 statements, the oracle conjunction and separate algebraic separation are present. No lower bound with a supplied scale follows here. |
| A7-P | [T9](T9_coord_05.md), `c4a92e0` | The bounded score and conditional tolerance are correct. [T2](T2_coord_01.md) needs different constants to invoke this theorem directly. |

## Independent audit of L2

**A7-H.** Take a real function space $H$ of dimension $k$ containing $1$ and a fully supported finite reference $U$. Replacing one column of a determinant-maximizing unit-ball basis by $h/U|h|$ gives the unit bound on that coordinate. The zero function is separate. In particular
$$s(x)=\sup_{h\in H,\ U|h|\le1}|h(x)|\le\sum_i|h_i(x)|,\qquad Us\le k.$$
Truncate at $s\le k/\eta$, obtaining a set $A$ of reference mass at least $1-\eta$. Taking any smaller set given by the same cutoff on the sum of basis magnitudes works as well. On $H1_A$ the expected squared norm of $D_\theta-U$ as an $L^2(U)$ functional is at most $k\delta$, by summing over an orthonormal basis. There is one choice $D$ good for the **entire** subspace. Rank loss under truncation can only decrease the sum. Since $U(h^21_A)\le(k/\eta)(U|h|)^2$, the signed discrepancy $r(h)=(D-U)(h1_A)$ obeys $|r(h)|\le cU|h|$, $c=k\sqrt{\delta/\eta}$. This controls queries of arbitrarily large amplitude.

For an independent positivity check, take the compact box of vectors $0\le b\le2c$ on the finite alphabet. Its image $h\mapsto U(bh)$ in $H^*$ has support function $2cUh_+$, which dominates $cUh-r(h)$ since $Uh+U|h|=2Uh_+$. Separation realizes this functional by one such $b$. Add $bU$ to $D|_A+U|_{A^c}$. Its integrals are $(1+c)Uh$ for every $h\in H$, so division by $1+c$ gives a probability $P$ even if the correction vanishes on some atoms. The common submeasure $D|_A/(1+c)$ gives
$$\operatorname{TV}(P,D)\le \frac{c+D(A^c)}{1+c}\le\frac{\eta+2c}{1+c}.$$
The second inequality uses $|D(A)-U(A)|\le c$ by the constant query. No absolute continuity of $P$ relative to $D$ is needed. This argument verifies the sign and normalization in L2-H.

**A7-C.** Conditional on a fixed list of alphabet permutations the words are independent. Both draws use the same permutations. Resampling permutations for each word instead would destroy the separation. For centered orthonormal symbol contrasts $b,d$ the permutation average at two unequal inputs is $-\langle b,d\rangle/(q-1)$ by subtracting the diagonal from the all-pairs sum. At equal inputs it is $\langle b,d\rangle$. Tensor products therefore diagonalize the second-moment matrix of the discrepancies and the constant entry vanishes. On a support of size $\ell\le t$ the word projection is uniform even for fixed permutations. For $\ell>t$ the zero difference polynomial contributes $q^{-t}$. The remaining contribution in absolute value is bounded by
$$\sum_{j<t}\binom\ell j q^{-j}(q-1)^{j-\ell}\le (2/(q-1))^\ell.$$
Indeed a nonzero polynomial has fewer than $t$ distinct roots, and agreement on any prescribed $j$ coordinates has probability $q^{-j}$. The ratio of the last bound at $\ell=t+1$ to $q^{-t}$ is $2^{t+1}(1-1/q)^{-t-1}/q=o(1)$ for both choices of $t$.

For a separate count, there are $q^{t-j}-1$ **nonzero** degree-$<t$ polynomials vanishing on any specified $j<t$ coordinates. Inclusion-exclusion on those polynomials gives
$$\Pr_D(K=0)=q^{-t}\sum_{j<t}(-1)^j\binom qj(q^{t-j}-1).$$
Subtracting the independent probability $(1-1/q)^q$ leaves an alternating remainder starting at magnitude $a_t=\binom qt/q^t$, offset by $(t/q)a_t$. Since $a_{t+1}/a_t\le 1/(t+1)$, the claimed lower bound $1/(4t!)$ holds eventually even for fixed $t\ge2$. This check does not assume independent agreements beyond $t$.

**A7-S.** For $d=q^2$, all positive integer differences are below $2d^3$. Modular equality is integer equality once $M>4d^3$. Equality of two such signed differences forces equality of the index differences since the squared residuals differ by strictly less than $2d^2$. Their index sums then agree by division by the nonzero difference. Thus two distinct common points at nonzero translation are impossible, even for identical masks. This argument requires $q$ sufficiently large as stated.

For a nonblank letter the reference mass is $\rho\pi(x)/M$. Each label lies in exactly $q$ translated masks for a fixed word. Thus positive-mass densities are independent of $\pi$ and every scalar is affine in it. Versions on null atoms contribute zero. The cyclic shift acts transitively on labels and preserves the reference after shifting observations. Convexity makes the uniform weights optimal for either integrated norm, including optimization over the boundary.

An alternative derivation conditions on the actual nonblank words under a **uniform label**. The conditional label is uniform over the $J$ common points. Relative translations have probability $J/q^\ell$ each, since there are $J$ compatible initial positions among $q^\ell$ possible choices of the translated mask points containing the truth. Their probabilities sum to one by counting all ordered point choices. This removes the possibility of dividing by zero at $J=0$. Given $J>0$ the normalized power deficit is $1-J^{a-1}$ and the maximum-norm deficit is $1-1/J$. When $\ell\ge2$ only a zero shift vector can have $J>1$. This yields precisely the factor $q^{-\ell}(K_\ell-K_\ell^a)$, with $K_\ell^a$ replaced by $1_{\{K_\ell>0\}}$ for risk. Zero and one nonblank give $J=M$ and $J=q$. The prior is solely a calculation at the minimizing weight. The frozen risk follows by F1.

**A7-D.** Fix all query functions on the transcript at $U$, include constants, and apply H after C. For $k\le q^{t/4}$, $\eta=q^{-4}$ gives $c\le\sqrt2 q^{2-t/4}$, eventually $\le q^{-4}$. Matching that span forces identical paths by induction, including early stops. The bound $\operatorname{TV}(P^2,D^2)\le2\operatorname{TV}(P,D)$ costs at most $6q^{-3}$ for a test in $[0,q]$. The power-to-indicator comparison costs at most $2(q^{1/(M+2)}-1)$ across both original laws. Both losses are $o(1/t!)$ since $\log(t!)\le t\log t=o(\log q)$. This leaves at least $1/(8t!)$ in the conditional numerator. For $\rho=1/(nq)$, $B_2\ge1/(8q^2)$ uniformly including $n=2$. The remaining terms lie in the common interval $[0,q^{-2}\binom n3\rho^3]$ so their **difference** costs at most $1/(6q^5)$. The gap is at least $1/(128 q^4 t!)>1/(2M)$ eventually. The two accuracy intervals are disjoint. This applies also to a lower endpoint within $E/(4M)$ of $T$ since $E\le1$.

A challenge using exact real encodings fails under these quantifiers. On a **countable** set of admissible mass vectors one real projection can separate them by avoiding countably many proper hyperplanes. Here $P$ may have arbitrary real entries. Finite support does not imply rational masses. The argument would also need rechecking if the reference exposed its atom masses to the integrand or if a query returned an entire function of a parameter.

**A7-R.** With $\rho=L/(n+L)$ the ratio $B_\ell/B_2$ for $\ell\ge3$ is $(2/\ell!)L^{\ell-2}\prod_{j=2}^{\ell-1}(1-j/n)$. The two-position constraints cost fewer than $q^4$ dimensions. For each unordered pair of positions the probability that all $\ell$ words agree on both positions is $q^{2-2\ell}$ by the matching marginals, even after correction. Thus the normalized excess outside two nonblanks is bounded by
$$4q^2(L^{-1}+L^{-2})+\sum_{\ell\ge3}(L/q^3)^{\ell-2}/\ell!=O(q^{-1/2}).$$
For $n=2$ the actual upper tail is empty. The conditional numerator is at most one by the mean-one constraint, so both normalized scores are bounded by two eventually. Their gap is at least $1/(16t!)$, strictly exceeding $4/(128t!)$. Since $M<(2q)^8$, fixing $t>\max(40,32A+8)$ allows the transcript and marginals for any fixed degree $A$. The quantifier order is $\forall A\,\exists\epsilon_A>0$. Fixing the degree first also rules out a fully polynomial relative scheme and a fixed polynomial budget with relative error tending to zero on every array. A polynomial degree depending on the tolerance remains possible. The witness law in each cell may depend on the algorithm. A single failing array for a given polynomial procedure can select the worse of the two inputs cellwise.

**A7-B.** The gap between consecutive Bonferroni truncations at orders $t-1,t$ is $\binom mt p^t\le \lambda^t/t!$ for $\lambda=mp$. The independent excess dominates the probability of exactly two agreements, at least $\lambda^2/(4e)>\lambda^2/12$ for $m\ge2$, $0<\lambda\le1$. This follows from $\log(1-1/m)\ge-1/(m-1)$. If $m<t$ the laws coincide. The bound follows on division. The comment on a common extra tail holds for mixing in the same tail law with the same weight, by linearity and nonnegativity. Arbitrary dependent additions to an agreement count are outside that argument.

## Independent audit of R2 and the combined declaration

**A7-F.** A blank with probability $u^{1/n}$ and otherwise the true label realizes exactly $u(1-1/M)$ on a legal cell. Reveals are error-free and on all blanks the correct probabilities of a rule sum to one across labels. Uniform guessing attains the resulting lower bound including $u=0,1$. The array on $\mathbb N$ is chosen before varying either rate or regime, in agreement with [Family, risk and onPath](../../Statement/Realization.lean#L131-L138).

The selector $M>n^2$ works eventually for exponential paths since $e^{n\gamma}\ge(n\gamma)^3/6$ and fails eventually for linear paths since $n\ge\gamma$ suffices. For positive rates separated by $\Delta$, the unrounded values in either regime differ by at least $n\Delta$. Once $n\Delta\ge1$ their ceilings are distinct in the same order. Equality persists identically. For each fixed rate take the maximum of the thresholds for the finitely many cuts and eventual admissibility. This includes repeated cuts and the empty set. The onset is inside the rate quantifier. A stronger uniform claim would fail, for example with distinct prescribed values at a cut and on each adjacent interval. At each $n$ a rate just to the left of a cut shares its ceiling.

The two-cut specialization uses lower-endpoint priority. If $a=b$ both endpoint clauses in the disjunction can hold, and the required sequence identity ensures consistency. If $a<b$ an isolated reliable upper endpoint is allowed. Consequently these cuts need not equal extremal rates under arbitrary prescriptions. Choosing genuine interior $p$ and endpoints as in R2-B gives the claimed extremal rates. Since $1-1/M\to1$ and is eventually nonzero, convergence in either direction transfers by multiplication or division. The informal R2-X follows because $1-u+u/M$ lies between $\max(1-u,1/M)$ and twice that maximum. Taking a minimum with a convergent finite sequence commutes with both extended lower and upper limits by squeezing against fixed levels just above and below its limit. The logarithm at zero causes no loss. R2-X is outside the formal type.

**A7-O.** [RateAndOracle](../../Statement/RateAndOracle.lean#L12-L47) is a conjunction. The first pair of assertions matches [boundary](../../Statement/Boundary.lean#L116-L132) including the finite index universe, both regimes and the single common family per prescription. The next three assertions match [obstruction](../../Statement/ExactObstruction.lean#L76-L87). The last assertion also includes [separation](../../Statement/ReliabilitySeparation.lean#L162-L167), which the oracle conjunction alone need not replay. The oracle counterexamples do not prescribe any asymptotic path.

For a separate check of the ratio, let $a=d+2$, $t_i=a^{i+1}$, $Z=\sum_i t_i$, $w_i=t_i/Z$, $r_i=t_i^{-2}$. At two observed levels, choosing the more reliable bit is optimal for equally likely labels. When reliabilities correspond to errors $p\le q\le1/2$ the likelihood differences for agreement and disagreement are $1-p-q$ and $q-p$ respectively. The rule has the same conditional error $p$ for either truth. Therefore $E(w)=\sum_{ij}w_iw_j\min(r_i,r_j)$ and $Z^2 E(w)=\sum_{ij} a^{-|i-j|}\le d(1+2/(d+1))\le2d$. The normalized query at level $i$ averages its two bit responses, giving a linear functional of $w$ even at zero weights.

Match $k$ such rows from the run on $w$, together with mass and the row $1/t_i$. Support reduction preserves all of them on at most $k+2$ points, by moving along any column dependence until a weight reaches zero. The matching vector $v$ then has $E(v)\ge\sum_i(v_i/t_i)^2\ge d^2/(Z^2(k+2))$. This gives the strict ratio under $2(k+2)<cd$. The public levels and $w$ precede the deterministic plan, $v$ can depend on it. The theorem asserts identical final outputs, with matching replies supplied by the proof. Distinct inputs are forced for $0<c\le1$. For $c>1$ the inequality alone allows equality of the inputs. At $c=1/2$ the two square-root accuracy intervals are disjoint. The two batches for recovery integrate the mass and the error mass of each level and require no division, so null levels are harmless. The number $2d$ is a sufficient budget. There is no assertion of exact minimality or of a lower bound for costs depending on a risk scale.

## Independent audit of T9

**A7-P.** Put $H(z)=\sum_{i<j}\min(z_i,z_j)$, $G=\sum_i w_i z_i-\|wz\|_{M+2}$, $W=\int H$ and $r=E$. Retain in the norm any coordinate $i$ maximizing the **unweighted** $z_i$. Then
$$0\le G\le\sum_{j\ne i}w_jz_j\le\sum_{j\ne i}\min(z_i,z_j)\le H.$$
This handles ties, $w_i=0$, singular observations and vanishing vectors. For $H=0$ also $G=0$, so assigning the ratio zero preserves $Hh=G$. The product likelihood entries are measurable, and the norm, minima and piecewise ratio give measurable functions. Integrability follows from the sum of the densities. The mass identity needs only finite sums. With domination the integral of the weighted sum is one, giving $\int Hh=1-\mathrm{powerIntegral}$ for each $w$. Only when $W>0$ does $H/W$ define a probability density. The theorem itself uses the unnormalized identity, safe even when $W=0$.

For the mass bounds, each sample pair contributes at most $2r$ by the equal two-label test and every weighted deficit from a maximum is at most $H$. The dual gives $r\le W\le M(M-1)r$. Write $t$ for the Fourier score. For $W/2\le A\le2W$, $|z-t|\le\epsilon W$ and $y=\max(0,z-2\epsilon A)$,
$$0\le t-y\le\epsilon W+2\epsilon A\le5\epsilon W\le r/(4M)$$
if $0\le20M^3\epsilon\le1$. For $W=0$ the assumptions force $r=A=t=z=0$. This verifies the input to [P1](P1_coord_01.md), including endpoints and the displayed success factor three. The type does not assert that any algorithm produces $z$ or $A$.

**Compatibility challenge.** At $K=M(M-1)/2$, T2's original $\eta=1/(1024MK)$ and $\epsilon=30\eta$ give $20M^3\epsilon=(1200/1024)M/(M-1)>1$. Its subtraction $40\eta A'$ also differs from T9. The original sharper T2 argument can stand separately. To use T9 directly take $\eta=1/(4096MK)$, $\epsilon=30\eta$ and subtract $60\eta A'$. Then $20M^3\epsilon\le2400/4096<1$, and $|A'-W|\le3\eta W$ implies the required factor two. The loss is at most $150\eta W$ on the event of the estimates. This resolves the constant mismatch without certifying the simulation.

## Tightness and cost

All comparisons use one array fixed across rates and both ceiling laws. A7-F supplies witnesses, A7-O concerns a single binary cell, and A7-P requires the stated estimates. The exact power score is the one in [PowerFinite](../../Statement/PowerFinite.lean#L22-L29), $p=M+2$, which equals the Fourier score under domination.

| Test | Full mixture and exact power | Scope of the audit |
| --- | --- | --- |
| Finite accuracy | Both lie in $[1-\sqrt{1-r},r]$ by F1 and X1. | A7-P retains this. A7-O excludes a uniform budget independent of $d$ without scale. L2-D and R exclude sharper estimation tasks only. |
| Error exponents | Both lower and upper limits match those for risk on both grids, including zeros. | Same for A7-P on eventual validity. L2-D witnesses have exponent zero. L2-R witnesses have both limits infinite for exponential and zero for linear growth. |
| Success exponents | Power retains both limits. The mixture may halve the exponential rate by I3. Both linear limits vanish. | A7-P retains both limits by factor three. L2-D risk witnesses have both success exponents $\gamma/4$ for exponential and zero for linear growth. L2-R success exponents vanish in both regimes. |
| Endpoint sets | Both exact scores preserve both sets and all boundary memberships under both laws. | Same for A7-P on eventual validity. For every positive rate L2-D has risk tending to one and L2-R to zero. Neither pair excludes agreement on these tests. A7-F checks R2's endpoint table. |

For L2-D, the one-nonblank success contribution $B_1/q$ is of order $q^{-2}$ and all contributions from two or more nonblanks together are $O(q^{-2})$ by the second factorial moment. For L2-R, both risks are of order $L^2(1+L/n)^{-n}/q^2$ since normalized two-word probabilities stay bounded away from zero. Indeed the explicit alternating remainder costs at most $2/t!$ for fixed $t>40$. On linear paths $L=\Theta_\gamma(n^{5/16})$, so $\log(1+L/n)\to0$ while $n\log(1+L/n)\sim L$. On exponential paths $\log(1+L/n)\to\infty$ and $\log(L^2/q^2)/n$ stays bounded.

| Quantity | General $n,M$ | Exponential | Linear |
| --- | --- | --- | --- |
| L2-D worst-case scalar calls | $\exp(\Omega((\log M)^{3/2}))$ for $n\ge2$, $b=1$, $1/(4M)$ tolerance | $\exp(\Omega_\gamma(n^{3/2}))$ | $\exp(\Omega_\gamma((\log n)^{3/2}))$ |
| L2-R scale bits | $b=O(\log M)$, supplied risk-scale bits $O(n\log M)$ | $O_\gamma(n)$ and $O_\gamma(n^2)$ | $O_\gamma(\log n)$ and $O_\gamma(n\log n)$ |
| Recovery on L2 masks | At most $(q+1)^q$ scalar calls and polynomial extra work per mask at the recorded precision | $\exp(O_\gamma(ne^{n\gamma/8}))$ calls | $\exp(O_\gamma(n^{1/8}\log n))$ calls |
| T9 pointwise formula given $z,w$ | $M$ weights, simplex constraints and $O(M^2)$ arithmetic terms, $O(M)$ registers. Sufficient normalized error $1/(20M^3)$ | $O(e^{2n\gamma})$ terms and $O_\gamma(n)$ normalized fractional bits | $O_\gamma(n^2)$ terms and $O_\gamma(\log n)$ normalized fractional bits |

L2 allows free memory and postprocessing and solves the simplex optimization by symmetry. Its obstruction concerns the number of normalized scalar integrals. It makes no claim about the size of a parametric expression or the minimum storage. T9's pointwise count excludes forming product coordinates, computing $W$, optimizing and obtaining estimates. The exact deterministic cost of those tasks from individual observations remains open.

**Recovery check.** For each partial word $J$ the nonblank indicator that $J$ is contained in its mask, divided by the known $\rho$, retrieves $p_J$ by a unary query. In an intersection of $\ell$ masks, $\binom{K_\ell}j$ counts surviving partial words, so its expectation is $\sum_{|J|=j}p_J^\ell$. Binomial inversion gives the recorded formula. With dyadic input errors $\le2^{-P'}$ and clipping, each power loses at most $n2^{-P'}$. Each finite-difference coefficient has magnitude at most $q2^q$ and error at most $2^{q-P'}$. Summing over at most $(q+1)^q$ partial words with binomial probability weights confirms $P'=P+O(q\log(q+1)+\log(n+1))$. The denominator for the B terms uses $(nq)^n$ for D and $(n+L)^n$ for R. The change preserves polynomial working space with streaming. This is a sufficient recovery on the witness family. Neither minimality nor applicability to arbitrary laws follows.

## Primary references checked

* [Bayer and Teichmann, Corollary 2 and Remark 2, p. 3](https://arxiv.org/pdf/math/0502473#page=3) imply the finite support step used by A7-O by appending mass as a coordinate. They do not give A7-H's closeness to a chosen member of a low-discrepancy family. [Sanders, Lemma 5.5, p. 29](https://people.maths.ox.ac.uk/~sanders/fdns/notes.pdf#page=29) gives the determinant construction of an Auerbach basis.
* [Ezerman, Grassl and Solé, §II, equation (2)](https://arxiv.org/pdf/0908.1669#page=1) gives precisely the counting formula used in A7-C after setting the weight and length to $q$, distance to $q-t+1$, and dividing by $q^t$. The variance under coordinate permutations and the positive correction are further steps.
* [Feldman, Theorem 4.2 and proof, p. 17](https://proceedings.mlr.press/v65/feldman17c/feldman17c.pdf#page=17) uses a deterministic reference transcript with positive tolerance. [Feldman and Ghazi, Theorem 1.1, Definition 1.2 and Lemma 3.2](https://arxiv.org/pdf/1703.00066#page=4) study arity separation with tolerance in a learning model. Exact replies here require equality on every realized query. [Hinrichs, Novak and Woźniakowski, p. 3](https://arxiv.org/pdf/1106.2945#page=3) specify adaptive linear information with the same dependence on previous replies. [Sherstov, Theorems 2.6 and 8.1, equation (8.2)](https://arxiv.org/pdf/0906.4291#page=24) provides approximate-rank bounds. Polarizing a quadratic form using mixtures with point masses would require a common query list across those mixtures. This is unavailable for an adaptive transcript.
* [Bhattacharyya et al., Theorem 5 and Definition 7, pp. 4–5](https://arxiv.org/pdf/2502.10527#page=4) address overlap for two products given component distributions. [Fu, Theorem 1.2, p. 3](https://arxiv.org/pdf/2609.24235#page=3) treats relative TV error with a constant total number $K$ of mixture components and a factor $(n/\epsilon)^{2K}$. Both have different input access. Neither result contradicts L2's deterministic scalar query bounds.
* [Verdú and Han, §V, Theorem 7](https://web.mit.edu/6.441/www/reading/IT-V40-N4.pdf#page=7) characterize the strong converse for a channel using suprema over input processes. R2 allows the testing laws to change with $M$ within each row and requires a fixed family across the actual ceiling paths. The channel theorem does not prescribe these paths. [Goela and Raginsky, Lemma 4 and Corollary 2, equations (33)–(36), (41)](https://arxiv.org/pdf/1809.05073#page=9) give the parallel binary-channel mixture calculation related to A7-O. Equal errors for both truths transfer the equal-prior calculation to minimax here.
* [Veach and Guibas, §3.5, Theorem 2](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Veach95.pdf#page=5) and [Sbert and Elvira, equations (2.3)–(2.5) and §2.1](https://arxiv.org/pdf/1903.11908#page=4) describe importance sampling with a mixture denominator. For $W>0$ use pair densities $\min(z_i,z_j)/D_{ij}$ with mixture proportions $D_{ij}/W$ for positive sample overlaps $D_{ij}$. The denominator is $H/W$. The boundedness by this particular proposal and the P1 error margin require the additional T9 inequalities.

## Independent finite diagnostics

No reviewed claim relies on numerical evidence. These exact rational checks probe the word calculation and the translation factors. The first enumerates affine functions over four symbols and averages squared Walsh contrast means over the six balanced sign assignments per active coordinate. This reproduces the permutation second moments on the first $\ell$ coordinates. The second constructs each true label's observations directly with $q=2$, $M=256$, $n=3$, including a null word. It groups the equal nonzero joint label masses by their multiplicity $k$, independently recovering the coefficients of $k-k^{1/(M+2)}$. It computes the maximum-norm risk separately by summing the largest joint masses.

Python 3.14.10, exit 0.

```sh
python3 - <<'PY'
from fractions import Fraction as F
from itertools import product, combinations
from math import prod, comb
from collections import Counter,defaultdict

Q = range(4)
# The rows give multiplication by 0, 1, X, X+1 in F2[X]/(X^2+X+1).
mul = [[0]*4,[0,1,2,3],[0,2,3,1],[0,3,1,2]]
W = [tuple(x^b for x in mul[a]) for a,b in product(Q,repeat=2)]
def misses(words):
    return F(sum(all(i!=j for i,j in zip(x,y))
                 for x,y in product(words,repeat=2)),len(words)**2)
print(misses(W),misses(list(product(Q,repeat=4))))
signs = [tuple(1 if i in S else -1 for i in Q) for S in combinations(Q,2)]
for l in range(1,5):
    v = F(sum(sum(prod(b[i][x[i]] for i in range(l)) for x in W)**2
              for b in product(signs,repeat=l)),len(signs)**l*len(W)**2)
    print(l,v)
    assert v<=F(2,4**2)

M,n = 256,3
pi = [F(1,6),F(1,3),F(1,2),F(0)]
A = [32*i+i*i for i in range(4)]
for rho in [F(1,6), F(4,7)]:
    counts = Counter()
    joint = {}
    for c in range(M):
        masses = {None:1-rho}
        for i,p in enumerate(pi):
            if p:
                for j in (i//2,2+i%2):
                    masses[(i,(c-A[j])%M)] = rho*p/2
        assert sum(masses.values())==1
        for y in product(masses,repeat=n):
            counts[y]+=1
            m=prod(masses[o] for o in y)/M
            if c: assert joint.get(y,m)==m
            joint[y]=m
    coeff=defaultdict(F)
    for y,k in counts.items():
        if k>1: coeff[k]+=joint[y]
    B=[comb(n,l)*rho**l*(1-rho)**(n-l) for l in range(n+1)]
    assert coeff=={M:B[0]/M, 2:sum(B[l]*sum(p**l for p in pi)/2**l
                                      for l in range(1,n+1))}
    risk = 1-sum(joint.values())
    assert risk==sum((k-1)*c for k,c in coeff.items())
    print(rho,coeff[M],coeff[2],risk)
PY
```

Output in order of code and uniform no-agreement probabilities, contrast moments by support size, then $\rho$, coefficients at $M$ and $2$, and risk.

```text
3/16 81/256
1 0
2 0
3 1/9
4 1/27
1/6 125/55296 1871/10368 125561/165888
4/7 27/87808 208/1029 73903/263424
```

## Formal verification and outcome

I compared the following types against the claims. The coordinator runs the Lean builds, transitive axiom checks and dual-kernel replays under the [pinned environment](../ENVIRONMENT.md) with Lean 4.37.0-rc1. Use `bash scripts/verify.sh theorem Statement.X MinimaxTesting.Y` with the corresponding $X,Y$ below. No builds were launched for this audit.

| Claim | Source type | Revision | X | Y | Log and status at audit |
| --- | --- | --- | --- | --- | --- |
| R2-F/B | [boundary](../../Statement/Boundary.lean#L116-L132) | `b8d20b3` | Boundary | Realization.boundary | Pending in combined target |
| R2-F/B and I5–7 | [rateAndOracle](../../Statement/RateAndOracle.lean#L12-L47) | `4a2bb88` | RateAndOracle | rateAndOracle | Pending |
| T9 | [proposal](../../Statement/ProposalPrecision.lean#L43-L61) | `c4a92e0` | ProposalPrecision | Experiment.proposal | Pending |
| L2-H/C/S/D/R/B and R2-X | Informal claims reviewed above | `9ce2a7c` and `b8d20b3` | No complete target at these revisions | — | Open |

The mathematical and type checks raised no unresolved objection at these scopes. The T2 and T9 constants must be paired as described. None of these checks closes the general computational question. A promising challenge to the L2 route is whether non-binomial matched agreement moments can give disjoint finite-comparison intervals. The immediate formal follow-ups are [I8](I8_correct_01.md) and [I9](I9_agree_01.md) on the [board](../BOARD.md).

## I8 follow-up on L2-H

**A7-I8, sketch, 2026-12-21.** [I8-P](I8_correct_01.md) at `b5540f9` accepts any nonnegative reference probability, any nonnegative candidate probability, any truncation and any $c\ge0$ satisfying the simultaneous discrepancy bound on a subspace containing the constant one. The box argument in A7-H for the correction itself still works at zero reference masses. Use the coordinate box $0\le B_x\le 2cU_x$ directly. The upper support function remains $2cUh_+$. This does not force $P\ll U$, and the type makes no such claim. At $c=0$ the truncated candidate plus the discarded reference has exact mass and no adjustment is needed. At empty truncation the displayed upper bound may be vacuous, which is consistent.

The separate [truncation lemma](../../Statement/PositiveCorrectionBasis.lean#L129-L133) at `74000b5` assumes strictly positive $U$, positive rank $k$ and $\eta>0$. It needs no constant in the subspace or upper bound on $\eta$. The proof bounds the weighted unit ball in the ambient supremum norm by $\sum_x U_x^{-1}$, enabling the determinant choice. The simultaneous retained second moment follows by multiplying the pointwise estimate by $U_x|h(x)|$ and summing on the retained set. This is the first stage of A7-H. The two types at these revisions leave open selection from a random family by second moments. Neither is a query lower bound on its own.

| Claim | Exact type | Revision | X | Y | Log and status at audit |
| --- | --- | --- | --- | --- | --- |
| I8-P | [positive_correction](../../Statement/PositiveCorrection.lean#L64-L70) | `b5540f9` | PositiveCorrection | Correction.positive_correction | Pending |
| I8 truncation | [truncate](../../Statement/PositiveCorrectionBasis.lean#L129-L133) | `74000b5` | PositiveCorrectionBasis | Correction.truncate | Pending |

## Final follow-ups at `d62627a`

**A7-I8V, sketch.** The [selection and variance correction module](../../Statement/PositiveCorrectionVariance.lean) now addresses the averaging step for **finite** random families. For fixed $T$ and $H$ take the image of $h\mapsto 1_T\sqrt U\,h$ in ordinary Euclidean space. Its dimension $d$ is at most $k=\dim H$. The vector with entries $(D_i-U)/\sqrt U$ represents the discrepancy on this image. The expected squared length of its projection is at most $d\delta$ by summing the second-moment hypothesis over an orthonormal basis divided coordinatewise by $\sqrt U$. Therefore one index with positive weight has squared projection length at most $k\delta$, simultaneously controlling all $h\in H$ by Cauchy–Schwarz. Rank zero after restriction is harmless. Normalization of $U,D_i$ is unnecessary for this selection alone.

For the correction theorem, $U,D_i$ must be probabilities and $U$ strictly positive. The hypothesis is a second moment about $U$ for **every** test, without a separate unbiasedness assumption. It would be insufficient to bound only variance about the family's own mean. Truncation and selection bound the squared discrepancy by $k^2(\delta/\eta)(U|h|)^2$, yielding $c=k\sqrt{\delta/\eta}$ and then the TV estimate $(\eta+2c)/(1+c)$. At $\delta=0$, applying the premise to point indicators forces every positive-weight candidate to equal $U$. As before, the selected candidate can depend on $H$. This is the finite-family L2-H implication with a stronger denominator. Establishing the premise for random permutations remains separate.

**A7-I9, sketch.** [Agreement](../../Statement/Agreement.lean) uses [Matches](../../Statement/Agreement.lean#L21-L29) through the stated index inclusive. The zeroth moment is total mass one. The first set of weights $p$ may be signed. For $1\le t\le q$ with support in $\{0,\ldots,t-1,q\}$, the $t$th binomial moment forces the total weight at $q$ to equal $q^{-t}$. For an independent derivation interpolate the zero indicator on $0,\ldots,t-1$ by $L(k)=\prod_{i=1}^{t-1}(1-k/i)$. Its expansion in the binomial basis has coefficients $(-1)^j$ for $0\le j<t$ by evaluation on these $t$ points. For $k>0$ it equals $(-1)^{t-1}\binom{k-1}{t-1}$. This yields exactly the correction sign in `mass_formula`, including $t=1$ and $t=q$.

For any nonnegative integer $k$, put $R(0)=0$ and $R(k)=\binom{k-1}{t-1}$ otherwise. Then
$$\binom kt-\binom{k}{t+1}\le R(k)\le\binom kt.$$
Indeed for $k>0$ the difference $\binom kt-R(k)=\binom{k-1}t$ is bounded by $\binom{k}{t+1}$. The second weights $u$ are nonnegative with one additional moment, and their count $J$ may exceed $q$. Writing $a_j=\binom qj/q^j$ as before, the signed gap $(-1)^t(u[J=0]-p[K=0])$ lies between $a_t-a_{t+1}-(t/q)a_t$ and $a_t-(t/q)a_t$. For $t\ge2$ and $q\ge4t^2$, $a_{t+1}\le a_t/3$, $t/q\le1/4$, and $3/4\le t!a_t\le1$ by the product bound $(1-t/q)^t\ge1-t^2/q$. The lower constant is therefore at least $(3/4)(1-1/3-1/4)=5/16>1/4$. No word law is asserted to exist by these two declarations. The moment equations are standard, see [Prékopa, Vizvári, Regős and Gao, equation (1)](https://rutcor.rutgers.edu/~prekopa/04.pdf#page=4). The support-specific correction also agrees with the MDS enumerator checked above.

**Boundary diagnostic.** Solving the triangular moment systems directly for $q=4t^2$, with a reference atom at $q+1$, tests the absence of a support assumption on $J$. Output gives $t,q$, the collision mass and the signed gap multiplied by $t!$. Python 3.14.10, exit 0.

```sh
python3 - <<'PY'
from fractions import Fraction as F
from math import factorial, comb
def solve(q,t,m):
    a=[F(comb(q,j),q**j) for j in range(t+1)]
    w={m:a[t]/comb(m,t)}
    for j in reversed(range(t)):
        w[j]=a[j]-sum(p*comb(h,j) for h,p in w.items())
    assert min(w.values())>=0
    assert all(sum(p*comb(h,j) for h,p in w.items())==a[j] for j in range(t+1))
    return w
for t in (2,3,4):
    q=4*t*t
    p=solve(q,t,q)
    u=solve(q,t+1,q+1)
    z=(-1)**t*factorial(t)*(u[0]-p[0])
    assert F(1,4)<=z<=1
    print(t,q,p[q],z)
PY
```

```text
2 16 1/256 105/136
3 36 1/46656 6545/7992
4 64 1/16777216 357399/425984
```

| Claim | Exact type | Revision | X | Y | Log and status at audit |
| --- | --- | --- | --- | --- | --- |
| I8 selection | [select_member](../../Statement/PositiveCorrectionVariance.lean#L65-L72) | `d62627a` | PositiveCorrectionVariance | Correction.select_member | Pending |
| I8-H | [variance_correction](../../Statement/PositiveCorrectionVariance.lean#L116-L126) | `d62627a` | PositiveCorrectionVariance | Correction.variance_correction | Pending |
| I9 collision and zero masses | [mass_formula](../../Statement/Agreement.lean#L88-L93) | `d62627a` | Agreement | Agreement.mass_formula | Pending |
| I9 gap | [count_separation](../../Statement/Agreement.lean#L189-L194) | `d62627a` | Agreement | Agreement.count_separation | Pending |

I found no unresolved mathematical objection to these types. [T9](T9_coord_05.md) at `cbfd7de` now explicitly separates the original T2 constants and the compatible variant. Further work on the word laws, permutation discrepancies, translated-mask reduction and algorithmic conclusion requires its own audit and verification. The four-test computational question remains open.
