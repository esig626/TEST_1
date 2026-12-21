# Independent review of the screened program

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A23_screenaudit_01 / A23 |
| Agent and date claimed | screenaudit, 2026-12-21 |
| Starting revision | c93117db92f635cc6eb2db473368df89ef1a5177369515f49e733d288f8cc9a3 |
| Exact question and method | Check the actual law, fixed oracle, quiet and promised decisions and simultaneous probability claims of T38. |
| Dependencies and their verification status | T31 and T33, PilotArray, PilotProgram, PilotJoint and the joint execution type. |

## Verdict and history

I found no unresolved objection to [T38-A,P,S,Z](T38_coord_22.md) as clarified at `75c541c`. The actual joint statement is a conjunction of three implications. It supplies the ingredients for a per-array application. Its all-cell event certifies `Screened`. A stronger event for finite accuracy on active cells uses the original tape failures, as explained below.

| Date and revision | Step | Outcome |
| --- | --- | --- |
| 2026-12-21, `c241317` | Reservation | Started from the published assignment. |
| 2026-12-21, `c93117d` through `7ecae1c` | Reconstructed each branch and the uniform tape law | No change to PilotArray or PilotProgram between these two revisions. |
| 2026-12-21, `33ce96d` | Checked the [joint target](../../Statement/Execution.lean#L164-L172) | The three pilot files match `7ecae1c`. Sent the coordinator an example showing that a rejected active tape can be screened. |
| 2026-12-21, `75c541c` | Reviewed T38 clarification | Accepted. Finite accuracy refers to valid active tapes. An initial diagnostic incorrectly required a cyclic shift to align with intervals. Rotating the uniform elementary outcomes is already a permutation. The revised check counts every marginal directly. |

All claims in this review are **sketch** pending verification. The finite checks are diagnostics. I used the [frozen risk](../../Statement.lean#L63-L75), the [entire optimized mixture](../../Statement.lean#L112-L118) and the [brief](../BRIEF.md), with one experiment per admissible pair $(n,M)$ and no regularity across pairs. Within each comparison the same array serves all rates and both growth laws.

## A23-S. Pilot and promises

Let $r=e_n^\star$, $B_0$ the full mixture converse, $T$ the Fourier score for the equal mixture of the single-observation laws, and $v_{ij}$ the one-letter overlap, the integral of the smaller density. The finite upper bound $r\le (M-1)\max_{i\ne j}v_{ij}$ follows by selecting a largest density on the first observation, breaking ties measurably. Error from $i$ to $j$ contributes at most $v_{ij}$. Conversely for any rule and distinct labels, write $f_i,f_j$ for the sample densities and $K_i,K_j$ for the two selection probabilities. Since $K_i+K_j\le1$, the pointwise sum $f_i(1-K_i)+f_j(1-K_j)$ dominates $\min(f_i,f_j)$. Integration gives the corresponding inequality for the two errors. A product of one-letter minima is bounded by either product density, so $r\ge v_{ij}^n/2$. Both arguments cover ties, atoms, singular laws and arbitrary measurable spaces. Compare [C1](../../Statement/Certificate.lean) and [its proof of the overlap bounds](../../Statement/CertificateOverlap.lean).

Write $\ell(a)=1+\lfloor\log_2 a\rfloor$ for $a\ge1$. For the [ordinary screen](../../Statement/PilotScreen.lean), set $b=\ell(4M)+n^2+s$ and $\delta=2^{-b}$. Only off-diagonal pilot errors need to be at most $\delta$. Any off-diagonal reply strictly exceeding $2\delta$ gives $v_{ij}>\delta$. Otherwise
$$
r\le 3(M-1)\delta<4M\delta\le 2^{-n^2-s}.
$$
Thus the quiet answer zero is screened, using $x=T$ as the analytical approved witness. No sampling or prefix accuracy enters this branch. For $2^{-s}\le\min(\varepsilon,1-\varepsilon)$ the quiet cell satisfies $r\le\varepsilon$ and $r<1-\varepsilon$. The latter strict inequality matters at equality. A binary shared symbol of mass $3\delta$ with disjoint private symbols and replies $2\delta$ gives a positive quiet risk $(3\delta)^n/2$, violating the finite lower comparison for the output zero. Exact risk zero and tiny positive risk are different cases.

[Promised](../../Statement/PilotJoint.lean#L41-L65) separately fixes $b_0$ and $\delta_0=2^{-(b_0+2)}$. If all off-diagonal overlaps vanish, each off-diagonal reply is at most $\delta_0$. If one overlap is at least $4\delta_0$, that reply is at least $3\delta_0$. This proves exact separation by the same strict comparison at $2\delta_0$, plus a certified scale $\delta_0$ for **any** triggering pair. The promise concerns the largest overlap. Other positive pairs can be arbitrarily small. A gap of only $3\delta_0$ would admit the tie above. By C1 the all-zero branch is equivalent to $r=0$ and gives $B_0=T=0$. In the other branch [Work.deliver](../../Statement/WorkDeliver.lean#L18) applies with $b=b_0+2$ and the required fresh precision for the bin inputs. This is a composition with C1 and T33. The promise lemma alone has no program output. `resolve` uses the ordinary $b$, which can differ from $b_0+2$.

## A23-P. Fixed inputs and actual law

For each admissible cell fix $s\ge0$, $L\ge1$, $Q\ge440M^3$ integral, a pilot and replies. The same $L$ controls the entire array. The other choices can vary by cell. [ScreenProgram](../../Statement/PilotJoint.lean#L15-L39) assumes the lower bound on $Q$ even when quiet. On an active cell, [Replies](../../Statement/PilotProgram.lean#L28-L32) requires all of the following.

* For each ordered pair use the radix order from [T35](../../Statement/Radix.lean) with $J=nQ$, $d=$ `Cap.levels n M b Q`, $C=(d+2)^M$, $t=$ `Cap.digits n M b Q`. The target is the cumulative mass of codes with index strictly below $j$ for the **joint** rounded density vector under the one-letter mean law.
* For every pair, including diagonals, [close](../../Statement/PrefixLaw.lean#L29) requires exact endpoints $z(0)=0$, $z(C)=1$ and uniform error at most $2^{-t}$ at every $0\le j\le C$. Off the diagonal [Dyadic](../../Statement/Counts.lean#L65) additionally requires $z(j)=A_j/2^t$ with $0\le A_j\le2^t$ integral. The diagonal can be filled with its exact CDF for the proof. [Table.entry](../../Statement/TableTerminal.lean) skips that case. Off-diagonal replies exist by flooring the scaled true CDF, though this existence supplies no uniform cost for computing a reply.
* The oracle is a single fixed function for the whole run. Previous answers and tape bits can select the next index. Consistency of the function across **all** tapes is required by the finite mean identity. Individual on-demand error bounds with answers chosen after seeing the randomness do not imply this hypothesis. Monotonicity of the replies themselves is unnecessary. Since $A_{j+1}-A_j\ge-2$, correcting to endpoints $A_j+2j$ yields nonnegative masses totaling $D=2^t+2C$. Orientations may use different approximations.

[Active](../../Statement/PilotProgram.lean#L18-L24) forms the pool with exactly these integers and applies [Work.program](../../Statement/WorkProgram.lean). With
$$
K=2Ln(n+1)M(M+1),\qquad
N=M^2Q^3+2KQ^2,\qquad H=N(2n+2),\qquad R=\ell(KH)
$$
and $B=$ [Counts.bitBound](../../Statement/CountsBits.lean#L10), the finite input has $2^{HBR}$ equiprobable tapes. Each stage reserves blocks for the ordered pair and terminal state and two per letter for the reverse step and full code. Unread suffixes are still counted.

For a reached row with total $m>0$ and integer weight $w_i$, a block gives a uniform integer below $V=2^{\lceil\log_2 m\rceil}$. The probability of drawing $i$ in at most $R$ attempts is
$$
\sum_{k=0}^{R-1}(1-m/V)^k w_i/V
= \big(1-(1-m/V)^R\big)w_i/m.
$$
The missing probability is at most $2^{-R}$, including $m=1$ with zero active bits. Splitting a uniform tape at each reserved block justifies the product of these local factors even when the next row depends on the past. Conditioning on overall survival generally changes relative path weights. In [Work.loop](../../Statement/WorkLoop.lean) a failure contributes zero to the expectation of every terminal reward, including the constant one. The optimizer failure allowance $2Q^2/N\le1/K$ plus $H2^{-R}\le1/K$ bounds the complement of the actual valid tapes. This includes all rejections. [Work.probability](../../Statement/WorkPay.lean) applies the reward identity to the indicator of `precise` and takes a complement. There is no conditioning or second charge for direct accuracy.

For pool mass $P_0$ in integers and $W=D^n(J+1)^{nd}$, the proposal mass is $A'=P_0/(2W)$. A completed register $(u,v)$ for accumulated gain has $v>0$ by the reachable-state argument and [Payment](../../Statement/ResourcePay.lean). The fraction returned is
$$
\frac{P_0(Qu-44Nv)_+}{2WNQv}
=A'\max\{0,u/(Nv)-44/Q\}.
$$
Thus only one division by $N$ occurs. [Precise](../../Statement/DirectRisk.lean#L12) includes both [good](../../Statement/SamplingRisk.lean#L13) and [direct](../../Statement/DirectScore.lean#L14) for the supplied experiment. The latter ensures $0\le T-y\le r/(4M)$. [active_accept](../../Statement/PilotProgram.lean#L34-L65) only needs the approved part of `good`. The actual rejected output is zero via `Option.elim`, despite every such tape being invalid. [pack](../../Statement/PilotArray.lean#L23-L55) keeps multiplicities by a bijection of tapes with finite indices. Uniform sampling of distinct output values can change the law. `silence` instead has one index.

## A23-A. Coupling, events and asymptotics

[ArrayClaim](../../Statement/PilotArray.lean#L57-L91) takes an output array and supplies measurable index maps before quantifying over $L,r,B_0$. For $m$ indices, partition $[0,1)$ into $m$ consecutive half-open intervals of length $1/m$. Set the map arbitrarily outside this interval. This realizes every subset with its exact fraction, so each output coordinate is measurable. Use the same uniform real in all cells. The construction needs only finite output spaces, regardless of the measurable observation spaces. Assign arbitrary dummy values at $n=0$ or $M<2$. For actual programs instantiate the array after fixing the pilot, replies, parameters and experiments. There is no claim of one confidence set uniform over every choice of these inputs.

The event $F_{nM}$ used by `array_claim` is **failure of screening**. It is contained in the preimage of the exceptional set from `Accept`. For any coupling with the right marginals, the tail union satisfies
$$
\Pr\{\exists n\ge h,\ M\ge j\ \text{with }F_{nM}\}
\le \frac1L\sum_{n\ge h}\frac1{n(n+1)}
            \sum_{M\ge j}\frac1{M(M+1)}
=\frac1{Lhj}
\quad(h\ge1,\ j\ge2).
$$
Taking $h=1,j=2$ gives the measurable simultaneous event of mass at least $1-1/(2L)$. Sending $h$ to infinity with $j=2$ gives almost sure eventual success, uniformly over all valid label counts in each sufficiently large row. No independence between cells enters. The proof of [confidence](../../Statement/AllCells.lean) even handles outer probabilities. The uniform realization is existential. No random access to infinitely many bits at finite cost is assumed.

For the **stronger event**, take instead the preimage of the invalid-tape set from `Work.deliver` in every active cell and the empty set in quiet cells. The same bound applies. Its complement across the array certifies finite and direct comparisons on all active cells. The event stated by `ArrayClaim` can allow a failed active tape to pass when $r\le2^{-n^2}$ and its output is zero. The explicit diagnostic below realizes this distinction. A simultaneous finite claim with the promise variant can use the stronger event and C1 on its zero cells. The generic `Screened` property alone does not imply it.

To check [BothGrids](../../Statement/AllCellsTests.lean), choose any approved witness $x$ in each eventually screened cell. From the approved bounds,
$$
(1-1/(M+2)-1/(4M))r\le x\le r,\qquad
1-r\le 1-x\le (9/4)(1-r).
$$
Whenever $y\ne x$, one has $y=0$ and $0\le x\le r\le2^{-n^2}$. For any finite cap $c$, truncating the error exponents of $x$ and $y$ at $c$ gives identical sequences eventually, since on the changed entries the smaller exponent is at least $n\log 2$. Taking all caps proves equality of both lower and upper limits even for alternating zeros and positive values. The error exponents for $r$ and $x$ already agree in both limits by the fixed lower factor on $x$. Success changes by a factor at most two from $x$ to $y$ on these entries as $x\le1/2$. Finally $0\le r-y\le 1/(M+2)+1/(4M)+2^{-n^2}$ eventually. Both [ceiling paths](../../Statement/RatePaths.lean#L10-L22) diverge at every fixed positive $\gamma$, so every ordinary limit agrees. The event is obtained on the countable array before specializing to the uncountable family of rates. No summation over rates or uniform starting index for all small positive rates is needed.

## Tightness and cost

| Test | Full optimized mixture | Screened program in the stated probability scope |
| --- | --- | --- |
| Finite accuracy | [F1](../manuscripts/mixture.md) gives $1-\sqrt{1-r}\le B_0\le r$. | On valid active tapes $1-\sqrt{1-r}\le y\le r$ and hence $1-\sqrt{1-B_0}\le y\le 1-(1-B_0)^2$. A positive quiet risk loses the lower bound. The separate promise restores the zero case. |
| Error exponent | Both lower and upper limits agree with risk on the exponential and linear grids. | The same agreement holds almost surely on both grids, including infinity. |
| Success exponent | [W3](../manuscripts/mixture-gap.md) shows a possible factor-two loss on the exponential grid. Both exponents have lower and upper limits zero on the linear grid by the success floor $1/M$. | Almost surely the lower and upper limits agree with true success on the exponential grid and are both zero on the linear grid. |
| Rate sets | Both the zero and one limits agree with risk for every positive rate in either regime. | Almost surely both sets agree simultaneously on both grids, including any boundaries. No interval assumption is needed. |

The [W4 analytical expression](../manuscripts/fourier.md) has one parameterized single-observation integral, two $M$-dimensional Euclidean integrals, $M$ weight coordinates with $M$ nonnegativity constraints and one normalization, plus two scalar parameters. T38 concerns its randomized numerical evaluation. The numerical schedule grows with $n$ at fixed $M$. Neither `pack` nor the collection of all $C+1$ endpoints is a table to materialize.

For finite comparisons use dyadic pilots with $b$ fractional bits and integer numerators in $[0,2^b]$. Then the strict threshold is an integer comparison with 2. Arbitrary real pilots in the Lean type carry no such encoding guarantee. The [T36 schedule](../../Statement/ResourceBounds.lean) includes an $M^2(b+2)$ budget for such pilot values. At most $M(M-1)$ pilot calls are needed. For active cells add at most
$$
2M(M-1)(d+1)^2 + Nn(M-2)\ell(d+2)
$$
prefix calls, each at $t=\ell(6n)+M\ell(d+2)+\ell(Q)+(n+2)\ell(M)+bn$ fractional bits with $d=nQ(\ell(Q)+(n+2)\ell(M)+bn)$. Table preparation, decoding, gain arithmetic, tape size and storage are separate [modeled budgets](../../Statement/ResourceSchedule.lean), discussed in [A21](A21_costview_01.md). These bounds exclude computing the oracle answers. With $Q=440M^3+q$, the modeled totals have a polynomial envelope in $n+M+s+L+q+2$. At fixed auxiliary inputs, pilot calls scale as $O(e^{2n\gamma})$ and the envelope as $e^{O_\gamma(n)}$ on the exponential grid. On the linear grid these are $O_\gamma(n^2)$ and $n^{O_\gamma(1)}$. For either grid $b=O_\gamma(n^2+s)$ on the ordinary schedule. The promise option uses $b_0+2$ instead. Any growth in $b_0$ must be charged. There is no general deterministic cost or impossibility theorem in this audit.

## Primary comparisons

* [Bhattacharyya et al., equation (1), p. 1](https://arxiv.org/pdf/2502.10527#page=1) give the exact finite-alphabet overlap functional. [Yasaei Sekeh, Oselio and Hero, equations (8)–(9), p. 3](https://arxiv.org/pdf/1811.06419#page=3) record the fixed-prior comparison with binary Bayes errors. The worst-case bound here follows directly by controlling each label row.
* [Saad, Freer, Rinard and Mansinghka, Algorithm 3, lines 1–5, p. 5](https://arxiv.org/pdf/2003.03830#page=5) give the dyadic proposal and strict cumulative selection. The geometric factor above accounts for the cap and for all discarded tapes.
* [Vákár and Ong, Section 10, Lemmas 5–6, p. 29](https://arxiv.org/pdf/1810.01837v2#page=29) describe uniform realization and adding a failure outcome for subprobabilities. The finite partition here is a special case. Replacing the flag by zero at reporting time requires keeping the flag in the earlier validity test.
* [Howard, Ramdas, McAuliffe and Sekhon, Appendix A.1, equation (46) and following paragraph, p. 26](https://arxiv.org/pdf/1810.08240#page=26) sum error allowances over epochs and restrict them to a tail. The grid calculation above uses only countable subadditivity and two telescoping sums. None of these antecedents establishes the complete screened program claim. No priority claim is made.

## Independent diagnostics

I ran both blocks with `python3 -`, Python 3.14.10, exit 0. Integer arithmetic and fractions give zero arithmetic rounding error. These checks do not replace the requested proof replay.

### Rejection and a completed path at actual parameter values

Take $n=1,M=2,s=0,L=1,Q=3520$. Each label has one common symbol of mass $1/8$ and its own private symbol of mass $7/8$. The common symbol forces risk $1/16$, attained by uniform guessing there. The true overlap reply $1/8$ is active since $\delta=1/32$. Under the one-letter mean, the three symbol probabilities are $1/8,7/16,7/16$, so all prefix values are exactly representable. Only the common symbol has both density coordinates positive. Its two exponents equal the first $k$ with $2J^k\le(J+1)^k$.

Each retained code has corrected numerator 2 plus the scaled common mass if applicable. There are $2k+1$ exponent pairs with maximum $k$. With $a=J$, $c=J+1$, $S=c^{d+1}-a^{d+1}$, the finite geometric sum and its derivative in $a$ at fixed $c$ give
$$
\sum_{k=0}^d(2k+1)a^kc^{d-k}=(2a+1)S-2(d+1)a^{d+1}.
$$
[Table.scales_read](../../Statement/TablePowers.lean) contributes a factor 2 and summing both orientations another 2. This computes the actual pooled total without enumerating the grid. Its residue 8 modulo 16 and size greater than 8 rule out a power of two. Every attempt in the first row can reject by drawing all ones in its used bits. The probability $(1-P_0/2^q)^R$ is strictly positive for $q=\lceil\log_2 P_0\rceil$. This invalid tape returns zero and fails the finite lower bound, yet is screened since $1/16\le1/2$.

Conversely an all-zero tape picks the first positive pair, then terminal exponent pair $(0,0)$, and the unique corresponding bin and code. Equal positive coordinates and symmetric weights are preserved at every iteration. The [gain test](../../Statement/GainInteger.lean) reduces to $Q^4\le 8(Q-k)^4$ for $0\le k\le Q$. Equal ticks give stage gain $k/Q$ and accumulated gain $Nk/Q$. The code cancels $N$ algebraically in the payout. It bounds the output by $49065/10^6\le y<49066/10^6$. The exact score $T=(1-2^{-3/4})/8$ follows by maximizing the common-symbol deficit at equal weights. Raising to fourth powers gives $0.050<T<0.051$, so $0<T-y<1/128=r/(4M)$. The two printed rows are $b,K,Q,d,t,N,H,B,R,HBR$, then the common exponent, first-row width, residue, tick and floored millionths.

```python
from fractions import Fraction as F
w = int.bit_length
n,M,s,L = 1,2,0,1
Q,b,K = 440*M**3,w(4*M)+n*n+s,2*L*n*(n+1)*M*(M+1)
J = n*Q
h = w(Q) + (n+2)*w(M) + b*n
d = J*h
t = w(6*n)+M*w(d+2)+h
N = M*M*Q**3 + 2*K*Q**2
H = N*(2*n+2)
R = w(K*H)
B = 1+(t+2+M*w(d+2))*n+w(J+1)*(n*d)+w(M)*(n+2)
D,W = 2**t+2*(d+2)**M, (J+1)**d
W *= D
assert F(2*Q**2,N)+F(H,2**R) <= F(2,K)
assert F(1,8) > F(2,2**b) and F(1,16) <= F(1,2**(n*n))
print(b,K,Q,d,t,N,H,B,R,H*B*R)
lo,hi = 0,d
while hi-lo>1:
    j = (hi+lo)//2
    if 2*J**j <= (J+1)**j:
        hi = j
    else:
        lo = j
assert 2*J**hi <= (J+1)**hi and 2*J**lo > (J+1)**lo
def geom(m):
    a = J**(m+1)
    return (2*J+1)*((J+1)**(m+1)-a) - 2*(m+1)*a
for m in range(20):
    assert geom(m) == sum((2*k+1)*J**k*(J+1)**(m-k) for k in range(m+1))
pool = 4*(2*geom(d)+2**(t-3)*J**hi*(J+1)**(d-hi))
q = w(pool-1)
assert pool % 16 == 8 and pool > 8 and q <= B
assert 0 < 2*(2**q-pool) < 2**q
tick = max(k for k in range(Q+1) if Q**4 <= 8*(Q-k)**4)
num,den = pool*max(0,tick-44), 2*W*Q
m = 10**6
p = m*num//den
assert 49000 <= p < 50000
assert 8*(m-8*50000)**4 > m**4 > 8*(m-8*51000)**4
assert F(51000-49000,m)<F(1,128)
print(hi,q,pool%16,tick,p)
```

```text
5 24 3520 80960 60 175051571200 700206284800 971623 44 29934807366474137600
2441 953911 8 1426 49065
```

### Boundary checks and two couplings

The first loop uses units of $\delta/4$ for a true maximum overlap and two perturbed orientations, including negative replies and ties. All other overlaps can be set to zero. Counts report quiet cases, positive ties among them, active cases, cases meeting the zero-or-$4\delta$ promise and ties at true overlap $3\delta$. The CDF check uses units of $1/8$ and exercises a decreasing reply which gives zero corrected mass at that step. For 35 synthetic cells the last loop rotates $2^{14}$ uniform elementary indices before grouping them. Each marginal is uniform on its own number of indices. It compares the exact union probability with the sum of the marginal allowances actually used for nested and disjoint sets respectively.

```python
from fractions import Fraction as F
from itertools import product
from collections import Counter
counts = [0]*5
for n,M,s in product(range(1,7),range(2,10),range(4)):
    b = (4*M).bit_length()+n*n+s
    for j,a,c in product(range(25),range(-4,5),range(-4,5)):
        p = j+max(a,c)
        if p <= 8:
            assert (M-1)*j*2**(n*n+s) < 4*2**b
            counts[0] += 1
            counts[1] += int(j>0 and p==8)
        else:
            assert j>4
            counts[2] += 1
        if j==0 or j>=16:
            assert (p<=8)==(j==0)
            counts[3] += 1
        counts[4] += int(j==12 and p==8)
print(*counts)
z = [0,5,3,4,8]
true = [0,4,4,4,8]
assert all(abs(x-y)<=1 for x,y in zip(z,true))
mass = [v-u+2 for u,v in zip(z,z[1:])]
assert min(mass)==0 and sum(mass)==8+2*4
print(*mass)
L = 3
cells = list(product(range(1,6), range(2,9)))
D = 2**14
for nested in [True,False]:
    offset,maximum = 0,0
    union = set()
    marginal = F(0)
    for n,M in cells:
        K = 2*L*n*(n+1)*M*(M+1)
        slots = 2**(10+(n+M)%5)
        count = 2*slots//K
        stride = D//slots
        bins = [((x-offset)%D)//stride for x in range(D)]
        assert len(set(bins))==slots and set(Counter(bins).values())=={stride}
        bad = {x for x,i in enumerate(bins) if i<count}
        assert len(bad) == stride*count
        union.update(bad)
        maximum = max(maximum,len(bad))
        marginal += F(count,slots)
        if not nested:
            offset += len(bad)
    total = F(len(union),D)
    assert total == (F(maximum,D) if nested else marginal)
    assert total<=marginal<=F(1,2*L)
    print(total,marginal)
```

```text
116928 15552 271872 155520 192
7 0 3 6
227/8192 1639/16384
1639/16384 1639/16384
```

## Formal verification and outcome

| Claim | Exact Lean type and proof | Revision | Audit status |
| --- | --- | --- | --- |
| A23-A | [`MinimaxTesting.Pilot.array_claim : ArrayClaim.{u}`](../../Statement/PilotArray.lean#L57-L91) | `c93117d` | Source accepted |
| A23-P | [`MinimaxTesting.Pilot.active_accept`](../../Statement/PilotProgram.lean#L34-L65) | `c93117d` | Source accepted in `screen_program` |
| A23-S,P | [`MinimaxTesting.Pilot.screen_program : ScreenProgram.{u}`](../../Statement/PilotJoint.lean#L20-L39) | `7ecae1c` | Source accepted |
| A23-S | [`MinimaxTesting.Pilot.promised : Promised.{u}`](../../Statement/PilotJoint.lean#L41-L65) | `7ecae1c` | Separate threshold lemma |
| A23-S,P,A | [`MinimaxTesting.Pilot.joint : Joint.{u}`](../../Statement/PilotJoint.lean#L67-L69) | `7ecae1c` | Three components |
| Joint target | [`MinimaxTesting.execution`](../../Statement/Execution.lean#L164-L172) | `33ce96dbdbceb1166c57995a6a2d8186e07bc6efc6db488e244dcf151b6844eb` | Reviewed pilot and related execution scope |

Use `bash scripts/verify.sh theorem Statement.Execution MinimaxTesting.execution` with the [pinned Lean 4.37.0-rc1 environment](../ENVIRONMENT.md). The coordinator owns the transitive axiom check, both kernels, their logs, exit statuses and clean repeat. No Lean process was launched in A23. Those checks for Execution are pending. The separate [Computation replay](../logs/computation-4639118.log) covers the earlier confidence and coupling statements in its joint scope. The diagnostics and my stronger-event derivation have no independent kernel replay in this record.

The screened array supports the two exponent tests and all limiting rate decisions at the stated confidence. It loses finite relative accuracy on positive quiet cells. [T40](T40_coord_24.md) pursues the stronger event for direct accuracy and the promised finite variant. [T39](T39_coord_23.md) pursues a common per-path cost statement. Neither branch supplies an unconditional finite test for exact zero at arbitrary bounded additive precision. See [W5](../manuscripts/precision.md) for the relevant distinction and [the board](../BOARD.md#research-avenues) for pending work.
