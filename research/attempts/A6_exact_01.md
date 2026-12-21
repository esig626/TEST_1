# A6 independent audit of exact scalar access and finite precision

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A6_exact_01, A6 |
| Agent and date claimed | exact_audit, 2026-12-21 |
| Starting revision | `d7b40f5`, published at `2867180` |
| Exact question and method | Independently audit I5–7 and T6-C by rederivation, attempted disproof, comparison with the declarations and literature, and rational checks. |
| Dependencies and their verification status | [I5](I5_construct_07.md) at `b64dd18`, [I6](I6_binary_01.md) at `d7b40f5` and `ea1414a`, [I7](I7_coord_04.md) at `ead7c9d`, [T6-C](T6_coord_03.md) at `a9f8f7a`. Revisions rechecked at `1d50900`. Coordinator handles kernel verification. |

## Claims under review

Let $d$ be the number of levels, $r_i\in[0,1/2]$ and $w$ a probability vector of length $d$. Write $e(w)=\sum_{i,j}w_iw_j\min(r_i,r_j)$. An observation consists of a level drawn according to $w$ and the true binary label flipped with probability $r_i$ conditional on level $i$. The experiment has $n=M=2$. A deterministic procedure knows $d$, may know $r$, and obtains up to $k$ exact scalar integrals under the hidden one-observation mean. The integrand may use the observation and its two densities relative to the mean.

| Claim ID | Statement | Label | Evidence | Dependencies |
| --- | --- | --- | --- | --- |
| A6-S | For $c>0$ and $2(k+2)<cd$, some fixed $r,w$ admit, for any $k$ linear observations, a matching $v$ with $e(w)<c e(v)$. | sketch | Sparse representation and diagonal estimate below | I5-A–C |
| A6-B | For all such $d,r,w$ the frozen risk is $e(w)$ and each scalar integral is linear in $w$. | sketch | Conditional testing and finite sums | I6 |
| A6-Q | Under A6-S the conclusion extends to equality of a procedure's output. For $4(k+2)<d$ every procedure fails test 1 somewhere on this family. A fixed $2d$-query procedure recovers the exact risk for this family. | sketch | Path argument and reconstruction below | I7, A6-S/B |
| A6-C | With the stated dyadic interface, zero decision, positive scale and separate oracle charges, the [T6-C work and storage bounds](T6_coord_03.md#precision-work-and-memory) suffice. | sketch | Integer coefficient and denominator bounds below | T6-F, C1, P1 for use of the enclosure |
| A6-L | The hard family admits scale-dependent deterministic recovery of test 1 and a randomized approximation with a fixed nonzero failure allowance. | sketch | Scope challenges below | A6-B |

## Attempt history

| Date and revision | Step | Outcome | First gap or loss | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `2867180` | Review I5 and I6. | No objection to the algebra or risk identity. | Sparse alternatives can have zero masses. | Their null levels make no contribution. |
| 2026-12-21, `ead7c9d` | Challenge the deterministic quantifier, strict ratio and recovery plan. | The theorem types match. | “Different risk scales” need not hold for $c>1$. | The finite impossibility uses $c=1/2$. |
| 2026-12-21, `a9f8f7a` | Check T6-C. | Arithmetic estimates hold with short replies. | Absolute accuracy alone permits arbitrarily long answer encodings. | Require dyadic replies or charge conversion to the oracle. |
| 2026-12-21, `1d50900` | Recheck both corrections. | Both concerns resolved. | Formal costs and kernel checks remain separate. | No changes to the theorem types. |

## Independent derivation and attempted disproof

**A6-S.** For a probability vector fixed in advance, intersect the simplex with the level sets of $k$ expectations and one auxiliary expectation. Choose a feasible point of minimum support. If it has more than $k+2$ nonzeros, a nonzero vector supported there annihilates the constant, auxiliary and query rows. Its components have both signs by the constant row. Move until the first weight reaches zero. This contradicts minimality. Redundant rows, $k=0$ and exact real coefficients pose no difficulty.

Set $a=d+2$, $t_i=a^{i+1}$ for $0\le i<d$, $Z=\sum_i t_i$, $w_i=t_i/Z$, $z_i=1/t_i$ and $r_i=z_i^2$. Grouping ordered pairs by index distance gives
$$
Z^2 e(w)=d+2\sum_{\ell=1}^{d-1}(d-\ell)a^{-\ell}
\le d\left(1+\frac2{a-1}\right)\le2d .
$$
The strict threshold forces $d\ge1$. Keeping the auxiliary row $z$ gives $d/Z=\sum_i v_i z_i$. Cauchy–Schwarz on its support and nonnegative cross terms give $d^2/Z^2\le(k+2)e(v)$. This yields the claimed strict ratio. The diagonal lower bound $Z^2 e(w)\ge d$ and $a^d\le Z\le da^d$ also verify the informal I5-D scaling. A large ratio requires $c$ small. At $d=1,k=0,c=5$ the hypothesis holds yet the two weights must coincide. The revised comment at `1d50900` correctly limits guaranteed distinctness to $0<c\le1$.

**A6-B.** At known levels with crossover probabilities $p\le q$, the likelihood advantage of the first bit's label, after removing the common level mass, is $1-p-q$ on agreement and $q-p$ on disagreement. Both are nonnegative. Choosing that bit minimizes average error for equal labels among randomized rules by linearity in the rule. Its error for either fixed label is $p$, hence it attains the lower bound on worst-case error from the equal average. Conditioning and summing over ordered levels gives exactly $e(w)$. This uses a single decision rule. Ties, noiseless observations and $q=1/2$ work without divisions.

The mean gives mass $w_i/2$ to $(i,b)$, and wherever positive the density of label $c$ there is twice its conditional bit probability. Thus the integral of any finite real-valued query is a weighted sum of the two-bit averages at each level. Arbitrary values of the densities on null observations wash out. Integrands inspecting the hidden mean's point masses directly would break linearity. They lie outside the interface.

**A6-Q.** Run a deterministic plan once on the dense $w$. Pad early stops with zero queries. Match the resulting list of coefficient rows by A6-S. Induction on the remaining depth forces identical answers and choices until the same stop on $v$, even for discontinuous selectors. In Lean `Plan.trace` supplies a sufficient list and `obstruction` records equality of final outputs. It does not define transcript objects. If both outputs pass, the shared $y$ satisfies $e(v)/2\le1-\sqrt{1-e(v)}\le y\le e(w)<e(v)/2$ for $c=1/2$, a contradiction. The base law precedes the plan quantifier and $v$ may depend on the plan. There is no universal pair matched by all plans.

Conversely the two batches of queries return $m_i=w_i$ and $f_i=w_i r_i$, since integrating label zero's density on $(i,1)$ recovers that error mass. Then $\sum_{i,j}\min(f_i m_j,m_i f_j)=e(w)$ even at zero mass. The plan uses $2d$ calls without knowing $r$. With public levels, $d-1$ masses and normalization suffice. No assertion of exact minimality follows. Restricting the unknown weights to rationals also changes the model. With exact reals and unrestricted postprocessing, a single row of rationally independent coefficients then identifies them.

**Prior work.** [Bayer and Teichmann, Corollary 2 and Remark 2, p. 3](https://arxiv.org/pdf/math/0502473#page=3) give the support result directly on including the constant function. [Goela and Raginsky, §III-E, Lemma 4 (33)–(36) and Corollary 2 (41)](https://arxiv.org/pdf/1809.05073#page=9) reduce the parallel binary symmetric channel to a mixture. Its equal-prior error is $pq+\min(p(1-q),q(1-p))=\min(p,q)$ when $(p,q)\ne(0,0)$. The zero pair is trivial. The equal-error rule above gives the minimax conclusion directly. [Hinrichs, Novak and Woźniakowski, p. 3](https://arxiv.org/pdf/1106.2945#page=3) describe the same dependency of a linear functional on earlier replies. [Lopes, Theorem 4 and Lemma 3 (68), p. 21](https://arxiv.org/pdf/1507.07094#page=21) uses indistinguishable signals for deterministic linear measurements of sparsity. His signals can be signed and the matrix is fixed. These references do not establish the specific adaptive quadratic risk separation on the simplex. I make no priority claim.

## Tightness, cost, impossibility and recovery

Use arbitrary arrays on the full admissible grid held fixed across $\gamma>0$. I7-L concerns a single cell. For T6 let $y$ be the stopped lower endpoint and $E=e_n^\star$.

| Test | Full mixture $B$ | I7 | T6 with certified inputs |
| --- | --- | --- | --- |
| Finite | $1-\sqrt{1-E}\le B\le E$ | Failure of a uniform finite budget at $n=M=2$. | The same guarantee for $y$, and $1-E\le1-y\le3(1-E)$ via P1. |
| Error exponents | Both limits agree with $E$ on both paths. | No exclusion on either path. | Same lower and upper limits as $E$ in exponential and linear growth, including zeros. |
| Success exponents | Possible factor two loss on the exponential path by I3. Both limits are zero for linear growth. | No exclusion on either path. | Both limits agree with true success on the exponential path. Both are zero on the linear path. |
| Endpoint sets | Both sets including boundary membership agree on both paths. | No rate membership excluded on either path. | Agreement for both sets including boundaries under each growth law. |

**A6-C.** Follow the [T6-C notation](T6_coord_03.md#precision-work-and-memory), with $k$ now the polynomial iteration count. Write $P_j=U_j/p^{h_j}$, $h_0=0$, $h_{j+1}=ph_j+1$. Then
$$
U_{j+1}=p^{1+(p-1)h_j}U_j+p^{ph_j}X-U_j^p .
$$
The first iterate is $X/p$ and the leading term of $U_j^p$ has strictly largest degree for $j\ge1$, yielding $D=p^{k-1}$. The coefficient $\ell_1$ norm $C_j$ of $P_j$ obeys $1+C_{j+1}\le 1+C_j+(1+C_j^p)/p\le3(1+C_j)^p$. Consequently $1+C_k\le3^h$. For all partial convolutions at $j<k$, the integer $\ell_1$ norm is at most $(3p)^{p h_j}$, which bounds intermediate sums of absolute products as well. The dyadic oracle error and rounding together cost at most $2^{-P}$. Clipping cannot increase it. Thus $nC_k2^{-P}\le\eta$ and $M/(N-M)+2A\eta\le\tau$ with the stated $N,\eta$.

For each count vector of total $s>0$, clear the objective denominator to $p^h s^{pD}2^{Pn}$. Each padded weight factor uses a numerator bounded by $s^{pD}$. The all-zero vector instead uses counts all equal to one. The sum of absolute contributions is at most $A3^h$ since the weight products sum to at most one at each degree. Cross-multiply **two** such fractions at a time, storing each minimum on its original denominator. A cumulative product of all $G$ denominators would invalidate the bit bound. With $\mathcal B$ the operand length called $B$ in T6, the claimed $O(\mathcal B)$ bits suffice for partial sums, comparisons, indices and the final subtraction of the radius.

| Resource | General cost outside the integration and scale oracles | Exponential | Linear |
| --- | --- | --- | --- |
| Formula and individual observations | $L=\sum_{j=0}^D M^j$ slots, including permutations. I7-R uses $2d$ calls on its family. | $\log L=\Theta_\gamma(nD)$ | $\log L=\Theta_\gamma(D\log n)$ |
| Parameters and constraints | Enumerate $G=(N+1)^M$ count vectors in $M$ coordinates. I7-R uses no optimization. | $\log G=O_\gamma(e^{n\gamma}n(b+n))$ | $\log G=O_\gamma(n^2(b+\log n))$ |
| Work and storage | $O((kp(D+1)^2+GL(M+pD+n+\mathcal B))\mathcal B^2)$ bits of work, $O((L+D+M+1)\mathcal B)$ bits of storage. I7-R needs $O(d^2)$ real operations and $O(d)$ registers. | Substitute $M=\lceil e^{n\gamma}\rceil$ and $\log k=\Theta_\gamma(e^{n\gamma}n(b+n))$. | Substitute $M=\lceil n\gamma\rceil$ and $\log k=\Theta_\gamma(n^2(b+\log n))$. |

These estimates follow by at most $p$ dense convolutions per step and $O(M+pD+n)$ integer operations per slot per count vector. Parameter powers and logarithmic ceilings can use repeated multiplication and binary lengths within the displayed allowance. The extra $\mathcal B$ covers such setup work. The lists of answers and coefficients can be scanned in order for each count vector. Schoolbook multiplication uses at most $\mathcal B$ shifted additions of $O(\mathcal B)$ bits each. Even [Harvey and van der Hoeven, Theorem 1.1](https://www.texmacs.org/joris/nlogn/nlogn.pdf#page=1), giving $O(\mathcal B\log\mathcal B)$ multiplication, would leave the slot count prohibitive. Neither the polynomial identities nor this cost analysis imply a polynomial runtime. As in [C1-C](C1_cert_01.md), account separately for any exact zero flag, the $O(M^2 b_0)$ positive-scale interval calls, their arithmetic, and the law-dependent integrals.

**A6-L, scope challenges.** I7 permits unrestricted computation between deterministic queries. It does not exclude a parameterized transform, randomized procedures allowed to fail, direct law access or a number of calls depending on a positive scale. Two informative checks on this distinction follow.

* Let $R$ be the random crossover probability and $R'$ an independent copy. The first exact query for $m=\mathbb E R$ decides zero, since $e=\mathbb E\min(R,R')\ge2m^2$. For positive $m$, take levels $(1/2)(3/4)^j$ ending at the first level at most $m^2/4$. Round each $R$ down to this grid, using zero below it. The new expected minimum is computed from survival probabilities by summing each interval length times its squared upper-endpoint tail. This costs $O(1+\log(1/m))$ exact calls, since $R$ is half the smaller of the two normalized likelihoods on positive atoms. The answer is between $(3/4)(e-m^2/4)\ge21e/32$ and $e$. This passes test 1 because $e\le1/2$ implies $1-\sqrt{1-e}\le(2-\sqrt2)e$. To test sharpness, using base $a=3$ still gives $Z^2 e(w)\le2d$ above. Adding $r$ as another preserved coordinate keeps $m$ fixed, at the price of one further support point. Here $m=\sum_i3^{-(i+1)}/Z$ has $\log(1/m)=\Theta(d)$, suggesting a matching lower bound along these scales.
* With public levels, sort their distinct positive values $u_j$ and put $u_0=0$, $\Delta_j=u_j-u_{j-1}$, $S_j=\Pr(R\ge u_j)$. Then $e=\sum_j \Delta_j S_j^2$. A linear query can return $\sum_j\sigma_j\sqrt{\Delta_j}S_j$ for independent random signs, by summing the signed coefficients of levels at most the observed $R$. Its square has expectation $e$ and variance at most $2e^2$ by the fourth moment calculation of [Alon, Matias and Szegedy, Theorem 2.2, proof](https://www.cs.swarthmore.edu/courses/CS91T/S23/hw/AMS-Frequency-Moments.pdf#page=4), which applies to these real coordinates. The mean of 150 independent squares has relative error at most $1/5$ with probability at least $2/3$ by Chebyshev for $e>0$. At zero all answers vanish. Multiplying the estimate by $5/6$ gives a value in $[2e/3,e]$ on the success event. This uses a fixed query count but depends on $d$ for preprocessing. The decision kernel in the frozen problem may already randomize. Here the additional randomness is in the computation of a bound.

## Independent rational checks

The reviewed proofs use no empirical claims. For a diagnostic I solved a four-row system by determinants, separately from the support elimination proof. The rows are mass, $z$, the first query $R$, and the second query $\mathbf 1\{R\ge\mathbb E R\}$. The code enumerates the two-label experiment directly, compares both errors against the equal-prior minimum and recovered risk, and checks ties and a zero-mass level. It also checks the first three polynomial iterates for $p=4$. These finite checks establish no universal claim.

Run with Python 3.14.10.

```sh
python3 - <<'PY'
from fractions import Fraction as F
from itertools import combinations, product

def check(r,u):
    x = list(product(range(len(r)), range(2)))
    def mass(c,y):
        i,b = y
        return u[i]*(1-r[i] if b == c else r[i])
    def likelihood(c,a,b):
        return mass(c,a)*mass(c,b)
    e = sum(min(likelihood(c,a,b) for c in range(2))
            for a,b in product(x,repeat=2))/2
    for c in range(2):
        assert sum(likelihood(c,a,b) for a,b in product(x,repeat=2)
                   if min((a,b), key=lambda y:r[y[0]])[1] != c) == e
    m = [sum(mass(c,(i,b)) for c,b in product(range(2),repeat=2))/2
         for i in range(len(r))]
    f = [mass(0,(i,1)) for i in range(len(r))]
    assert sum(min(fi*mj,mi*fj) for mi,fi in zip(m,f)
               for mj,fj in zip(m,f)) == e
    return e

d = 17
t = [(d+2)**i for i in range(1,d+1)]
w = [F(x,sum(t)) for x in t]
z = [F(1,x) for x in t]
r = [x*x for x in z]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def q(u):
    return [int(x >= dot(r,u)) for x in r]
rows = [[F(1)]*d,z,r,q(w)]
def det(a):
    return sum((-1)**j*b*det([c[:j]+c[j+1:] for c in a[1:]])
               for j,b in enumerate(a[0])) if a else F(1)
y = [dot(row,w) for row in rows]
for I in combinations(range(d),4):
    a = [[row[j] for j in I] for row in rows]
    D = det(a)
    if not D: continue
    v = [F(0)]*d
    for l,j in enumerate(I):
        v[j] = det([row[:l]+[b]+row[l+1:] for row,b in zip(a,y)])/D
    if min(v)>=0: break
else:
    raise AssertionError
assert [dot(row,v) for row in rows] == y and q(v) == q(w)
e,g = check(r,w), check(r,v)
print(I, 2*e<g, int(g/e), g>11*e)
print(check([F(0),F(1,2),F(1,2),F(1,7)],
            [F(1,3),F(1,3),F(1,3),F(0)]))

p,h,a = 4,0,[F(0)]
for j in range(1,4):
    b = [F(1)]
    for _ in range(p):
        c = [F(0)]*(len(a)+len(b)-1)
        for i,s in enumerate(a):
            for l,t0 in enumerate(b):
                c[i+l] += s*t0
        b = c
    b.extend([F(0)]*max(0,2-len(b)))
    b[1] -= 1
    a.extend([F(0)]*(len(b)-len(a)))
    a = [s-t0/p for s,t0 in zip(a,b)]
    h = p*h+1
    assert a[-1] and len(a)-1 == p**(j-1)
    assert all(p**h % x.denominator == 0 for x in a)
    assert 1+sum(map(abs,a)) <= 3**h
    print(j,h,len(a)-1,a[-1].denominator)
PY
```

Output, exit 0. The first line gives the support, a strict gap check, the integer part of the risk ratio and a check that it exceeds 11. The second line is the risk with tied and null levels. Remaining lines give iteration, $h$, degree and leading denominator.

```text
(0, 1, 8, 16) True 11 True
2/9
1 1 1 4
2 5 4 1024
3 21 16 4398046511104
```

## Formal verification

The independent review compared the following source types with the intended claims. Source links show the binders and definitions. Use Lean 4.37.0-rc1 and the [pinned environment](../ENVIRONMENT.md). With each row's module suffix `X` and theorem `Y`, the command is `bash scripts/verify.sh theorem Statement.X MinimaxTesting.Reliability.Y`. The coordinator manages transitive axiom checks, both kernels, logs and exit status.

| Claim | Type | Revision | X | Y | Kernel status at review |
| --- | --- | --- | --- | --- | --- |
| I5-A | [Normalized reduction](../../Statement/ReliabilitySparse.lean#L65-L68) | `6bffc26` | ReliabilitySparse | sparse | Pending |
| I5-B | [Threshold](../../Statement/ReliabilitySeparation.lean#L90-L96) | `b64dd18` | ReliabilitySeparation | separation_at | Pending |
| I5-C | [Any finite budget](../../Statement/ReliabilitySeparation.lean#L162-L167) | `b64dd18` | ReliabilitySeparation | separation | Pending separately |
| I6-M | [Mean](../../Statement/ReliabilityBinaryValue.lean#L70) | `d7b40f5` | ReliabilityBinaryValue | binary_mean | Pending |
| I6-L | [Positive atoms](../../Statement/ReliabilityBinaryValue.lean#L85-L86) | `d7b40f5` | ReliabilityBinaryValue | binary_likelihood | Pending |
| I6-Q | [Scalar value](../../Statement/ReliabilityBinaryValue.lean#L103-L104) | `d7b40f5` | ReliabilityBinaryValue | binary_value | Pending |
| I6-R | [Frozen risk](../../Statement/ReliabilityBinary.lean#L94) | `ea1414a` | ReliabilityBinary | binary_risk | Pending |
| I7-T | [Sufficient query list](../../Statement/ExactTrace.lean#L21-L22) | `1d50900` | ExactTrace | Plan.trace | Pending |
| I7-I | [Equal output](../../Statement/ExactObstruction.lean#L47-L52) | `ead7c9d` | ExactObstruction | indistinguishable | Pending |
| I7-L | [Finite test fails](../../Statement/ExactObstruction.lean#L60-L65) | `ead7c9d` | ExactObstruction | lower | Pending |
| I7-R | [Recovery](../../Statement/ExactObstruction.lean#L33-L40) | `ead7c9d` | ExactObstruction | recoverPlan_correct | Pending |
| A6-S/B/Q | [Joint target](../../Statement/ExactObstruction.lean#L76-L87) | `1d50900` | ExactObstruction | obstruction | Pending |

The conjunction uses `separation_at`. Its dependency replay need not include the separate existential `separation`. Likewise `bash scripts/verify.sh theorem Statement.Certified MinimaxTesting.Experiment.certified` at `119f6cb` checks the [slot and enclosure target](../../Statement/Certified.lean#L13), with no bit complexity conclusion.

## Outcome

No outstanding mathematical objection at the stated scope of I5–7 and T6-C. I also checked the written I6 and I7 records through `95c61f5`. Review of the mathematical argument does not promote the status of pending declarations. The bit costs and A6-L remain informal sketches. Next, check the recorded replay of `obstruction` from `1d50900` or a revision with identical sources and the separate targets as needed. The [board](../BOARD.md) retains the general computational question, including [T9](T9_coord_05.md). No unrestricted impossibility or general polynomial evaluation claim follows.
