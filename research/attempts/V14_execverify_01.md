# V14 · Independent review of integer execution

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V14_execverify_01 / V14 |
| Agent and date claimed | execverify, 2026-12-21 |
| Starting revision | a3f2392193e8d52808ec188662aeaf8890f2915d0578e4d54d0d8876dd57bd8e |
| Exact question and method | Review execution.md at a3f2392 against the original problem, primary sources and the verified declaration scopes. |
| Dependencies and their verification status | W14 at a3f2392. Classification passed both kernels at c81c698. Independent repeat tracked in the index. |

**Verdict.** Accept [the revised manuscript](../manuscripts/execution.md) at `607bd36e02a6be74f472e94a21a48c58f09e45a4034e62016bddc0722b89e839` for its stated scope. No mathematical objection remains. The coordinator's clean repeat of Classification is tracked in the [index](../VERIFICATION.md). This report reviews proofs, source correspondence and recorded outputs. I did not run Lean or either kernel.

## Claims

The labels refer to the existing [W14](W14_executionpaper_01.md) statements. My independent calculations below add no theorem. For W14-A–D fix any [frozen experiment](../../Statement.lean#L28-L75) on any measurable space, $n\ge1$, $M\ge2$, integers $b\ge0$, $K\ge1$, $Q\ge440M^3$, one distinct pair with mean-law overlap at least $2^{-b}$, and any fixed admissible replies as in (4), including the formal diagonal extension.

| Claim | Label | Quantifiers and evidence |
| --- | --- | --- |
| W14-A, Theorem 1 | proved | At least $1-2/K$ of all tapes complete with (2) and (3), including direct error against this experiment's Fourier score. [Delivered](../../Statement/PathDelivery.lean#L50), [direct](../../Statement/DirectScore.lean#L14), [Bounds](../../Statement/AllCellsTests.lean#L33). |
| W14-B | proved | All test functions of the accumulated gain extended by zero on abort have the capped mean. All ordered block lookups agree with full inversion. Preparation counts are those of §5. [Execution](../../Statement/Execution.lean#L107), [assembly](../../Statement/TableAssembly.lean), [program](../../Statement/WorkDeliver.lean). |
| W14-C | proved | Every visited row, completed word and completed prefix has the stated stage charges and integer bounds, including prefixes preceding rejection. [Short](../../Statement/Short.lean), [radix](../../Statement/RadixCost.lean), [registers](../../Statement/Registers.lean). |
| W14-D, Theorem 2 | proved | All tapes preserve the payout option, obey (10), $\mathcal U\le2\,\mathrm{units}$ and $\mathcal UP^2\le2\,\mathrm{work}$, and on completion both integers are below $2^P$ with denominator positive. [Billed](../../Statement/PathCharge.lean#L61), [Constraint](../../Statement/PathDelivery.lean#L19), [Payment](../../Statement/ResourcePay.lean#L53). |
| W14-P, Theorem 3 | proved | One exponent for `allBudgets` at every five-tuple of naturals and on both growth substitutions. [Measured](../../Statement/ResourceBounds.lean#L95), [Poly](../../Statement/ResourcePoly.lean#L9). |

## Attempt history

Assignment published at `310576e`. I read the [original formulation](../../README.md), [statement](../../Statement.lean), [brief](../BRIEF.md), [board](../BOARD.md), [A27](A27_coverage_01.md) and the manuscript against source at `c81c698`. I raised the following issues with the coordinator and compared each resulting diff on 2026-12-21.

| Revision | Objection and resolution |
| --- | --- |
| `a3f2392` to `4497e31` | At $M=1$ the literal call formula (10) could give a negative count, e.g. $n=K=Q=1$. The extension to all natural inputs now uses truncated subtraction and excludes accuracy claims at $Q=0$. The two malformed primary-source URLs in W14's attempt record are repaired. |
| `e452865` | The distribution does not specify a unique answer on a given tape. Added the second-coordinate-fastest order, floored midpoint and least-significant first bit. Checked `finProdFinEquiv` and `finFunctionFinEquiv` in pinned Mathlib, files `Logic/Equiv/Fin/Basic.lean` line 330 and `Algebra/BigOperators/Fin.lean` line 577, and both bisections. |
| `607bd36` | The non-strict row bound permits a $B+1$ bit reserve. It does not establish any row needs this many bits. In fact $D<2^{s+2+h}$ leaves strict slack for positive $n$. The text now gives the reserve only. |

No Lean source changed between `c81c698` and the final reviewed revision. These edits affect conventions or presentation. I rechecked the affected formulas, theorem scope and references.

## Independent audit

### Accuracy and access

The rule in the manuscript uses one pointwise simplex with the true label in the second argument of `alpha`. Evaluation randomness does not change that infimum. The comparison keeps the [full mixture](../../Statement.lean#L87-L118), including zero weights, a common auxiliary, and each label's own order and direction with the prescribed infinite-divergence conventions. Under the mean law, the weighted sum of product densities integrates to one. Thus the [power identity](../../Statement/PowerFourierTransform.lean#L176) yields precisely $T$, using the supplied experiment and mean law. The [approval predicate](../../Statement/ScorePrecision.lean#L12) alone would allow a different witness. The additional conjunct `E.direct` rules out that ambiguity.

For $A=\mathbb E L(x)$ the maximum-likelihood error under any label is bounded by the sum of its pair overlaps. Conversely, integrating $\min(x_i,x_j)\le x_i(1-\kappa_i)+x_j\kappa_i$ gives at most twice the worst error, so $r\le A\le M(M-1)r$. Multiplying the letterwise minima on the witnessing pair gives $A\ge2^{-bn}$. The inequalities $Q M^{n+2}\le2^{u-bn}$, $6nC\le2^{s-u}$ and $(1+1/J)^J\ge2$ verify all scale budgets. At $b=0$ identical laws remain admissible.

The [digit recursion](../../Statement/PushforwardGrid.lean#L27) accepts equality at the first threshold. Changes of density versions on a null set leave every prefix probability unchanged. [Replies](../../Statement/PilotProgram.lean#L28) allow every admissible table fixed before the tape. [Access](../../Statement/JointAccess.lean#L15) supplies mathematical witnesses. The external input supplies integers directly on distinct pairs, with real closeness on all pairs. The diagonal contributes zero and can be filled exactly. Opposite orientations may have different tables. The prefix event uses all coordinates of one observation.

For $\delta=2^{-s}$ and true bin probability $p_j$, the corrected numerator in probability units lies between $p_j$ and $p_j+4\delta$. Dividing by $1+2C\delta$ gives total absolute error at most $6C\delta$. One replacement at a time costs at most $6nC\delta M^n$ per orientation. For the mean law, $f_i\le M$ almost everywhere. The rounded product lies below $x_i$ and above $\beta^n x_i-M^n\beta^d$. The minimum and the norm support at the rounded vector transfer this to the mass and deficit. Summing the prefix terms over orientations and using the scale budgets gives $A/2\le A'\le2A$ and the uniform $10\eta A$ objective allowance with slack. A correction at a zero-probability letter need not keep it at zero. The lower bound on $A'$ uses the true overlap assumption.

### Proposal and optimizer

The two leading digits leave exactly $L_0$ consecutive codes. Corrected endpoint differences telescope, including plateaus. In (6) an invalid predecessor contributes zero, enforced by the [shift guard](../../Statement/IntervalStep.lean#L20). Summing the recurrence gives total at most $D^t$. The larger exponent gives the smaller terminal factor. Multiplying the transition probabilities along a surviving word cancels each cached increment and each intermediate forward count, leaving $\min(Z_{a_1},Z_{a_2})\prod_t c_{\xi_t}/T_0$. Summation gives $T_0=2WA'$. Division uses only positive selected rows. Strict inversion skips zero weights, including initial or terminal plateaus, and $M=2$ needs no interior letter probes.

The smoothed weights have floor $1/(MQ)$. Hölder support gives $v\cdot q=G_v/L\le1$ for positive $L$, hence each raw gain lies in $[0,MQ]$. Clearing the tick test gives $A_i(X_i^p/S_X)^{(p-1)/p}\le A_i-B_k$. The sign check is essential before powering, including when $X_i=0$. If $Y=0$ the separate rule returns zero. Floors at resolution $1/Q$ lose at most $\eta$ after averaging and smoothing. The normalized weight factors are $1+C_i/(M^2Q^4)$, and $c/D_0$ is the old-weight gain. Summing it reproduces (8) and substitution of $T_0$ in (9) gives exactly the clipped correction.

I recomputed the ideal-draw tail. In the log-weight potential the inequality $\log(1+t)\ge(1-\eta)t$ for $t\in[0,\eta]$ costs at most one $\eta$ on the comparator score. Smoothing and rounding cost two more, a comparator within $\eta$ of the supremum costs another, and $\log M/(N\alpha)\le\eta$ since $N\alpha\eta\ge M$. The upper side uses only rounding. Center the lower fixed comparator and the upper predictable score separately. Both are in $[0,1]$ before centering and the two squared sums have total expectation at most $2N$. Thus the interval $[F_*-6\eta,F_*+2\eta]$ misses with probability at most $2/(N\eta^2)$. Multiplying by $A'$ and allowing the uniform error gives $22\eta A$. The subtraction $44\eta A'$ covers this and increases the maximal loss to $110\eta A$. The bounds $A\le M^2r$, $r\le2T$, $Q\ge440M^3$ imply (2).

For row total $m$ and $a=\lceil\log_2 m\rceil$, exactly $(2^a-m)^R$ reduced tapes reject. The other tapes give equal multiplicities per threshold, including $m=1$ and exact powers of two. Unused bits multiply all counts equally. On a given branch, fresh suffixes give a product of retention factors, each at least $1-2^{-R}$. At most $H$ choices lose at most $H2^{-R}$ of the ideal good mass. Conditioning on completion could bias the path law. The proof compares unconditional good mass, with every abort outside it. Since $2Q^2/N\le1/K$ and $KH<2^R$, the claimed allowance follows.

### Work, widths and storage

I counted two probes, three cached entries per increment, $(n+1)V$ forward cells per distinct pair and $nVU$ terms, including guarded zeros. Shared power chains and terminal assembly cost $4nd+n+2+qV$ multiplications and $qV+M^2$ additions. The diagonal contributes only zeros to the latter sum. The short rows read the full total twice if the width test passes, then at most $\lceil\log_2 v\rceil$ more prefixes. Charging repeated summands gives $\sigma(v)$. The letter row uses the saved total and at most $(M-2)\ell(d+2)$ interior queries. Each interior call is counted both in the draw and as an oracle request. The [charged loop](../../Statement/PathCounter.lean#L39) retains the failed draw's scans, calls, trials and dispatch, charges no update for it, and adds nine payout operations only after all $N$ stages.

For position $r_i$, the decoder uses $r_i+14+d+6+1\le d+M+20$ units per letter and label. In the eager trial I obtained $g_0=6M^2+12M+27$ for $M\ge2$, counting the mass twice. The step costs $2Mg_2+12M+8$ including recomputation of each gain numerator from the old vector. Even with discarded words and zero coordinates, $b_i'\le M^nE_0$ bounds partial products. In (7) the exponents on $V_0$ for the two sides are at most $3p+4p(p-1)$ and $3p+(4p+1)(p-1)$. Both fit $4p^2$, and the factors separately fit, even when the result vanishes. The factor $M^2Q^4+C_i\le\Lambda$ and $D_0\le M^2Q^2\Lambda^t\le\Lambda^{t+1}$ give the triangular exponent on $u_1$. The accumulated score is at most $tMQ$. The reserve for $Nu_1$ together with $2W,T_0\le2^B$ covers both subtraction operands and both output integers. The final sign follows from the positive initialization and the positive denominators in every completed update.

Adding the shared preparation, scale, initial weights, all calls, the whole padded tape, the loop charge and payout gives exactly the displayed $\mathcal U$. Splitting preparation into the two groups bounded by `setup`, and using $9\le P$, gives the factor two. I checked [all scheduled terms](../../Statement/ResourceSchedule.lean#L13-L46) including the additive $P$ before the $P^2$ multiplier. With $\ell(t)\le t+1$ and truncated differences bounded by their first operand, all resource formulas and both substitutions have one polynomial upper bound. No exponential cardinal such as $2^{HBR}$ enters as a workspace array.

**Implementation interpretation (sketch).** The projection onto bit cost assumes indexed access, shared tables and powers, reusable scratch, a tape cursor and streaming counters. Index arithmetic, conversions, writes, guards, endpoint corrections and parameter preparation are implementation overheads. A bounded number of $O(P)$-bit operations per counted item with schoolbook arithmetic is consistent with $O(\mathrm{units}\,P^2)$ and $O(\mathrm{store})$ in this model. The export checks polynomial resource functions and component bounds. It provides no allocation trace, measured runtime, bit-machine simulation, or bound on the oracle's internal work. This distinction is maintained in §6.

## Tightness, cost and limits

For W14-A the following apply on the good tapes. Asymptotic statements for outputs require eventual approval on a path or the separate [joint event](../manuscripts/tapes.md#6-consequences-for-the-four-tests). Fix one experiment per admissible cell before choosing either grid or any positive rate.

| Test | Full mixture $B_{\rm mix}$ | Accurate fraction $y$ |
| --- | --- | --- |
| Finite | $1-\sqrt S\le B_{\rm mix}\le r$. | The margin $r\sqrt S/4$ absorbs $r/(4M)$ since $S\ge1/M$. The same bracket gives $1-\sqrt{1-B_{\rm mix}}\le y\le1-(1-B_{\rm mix})^2$. |
| Error exponent | The extended liminf and limsup match those of $r$ on exponential and linear grids. | Same on each grid by $r/2\le y\le r$, including exact zero probabilities. |
| Success exponent | [W3](../manuscripts/mixture-gap.md) gives an exponential-grid gap of $\gamma/2$ versus $\gamma$. Linear lower and upper exponents vanish. | $S\le1-y\le2S+r/(4M)\le9S/4$ preserves both lower and upper exponents on both grids. They vanish on the linear grid. |
| Rates | Both endpoint sets agree with the risk sets on each grid, including boundaries. | On each grid $r-y\le r/(M+2)+r/(4M)$ vanishes. Thus all real limits and both endpoint sets agree, including boundaries. |

The analytical count is one family of one-observation integrals, two $M$-dimensional Euclidean integrations, $M$ simplex coordinates with $M+1$ constraints, and two scalar parameters. The evaluator instead explicitly queries joint prefix probabilities to tolerance $2^{-s}$. For either $m=\lceil e^{n\gamma}\rceil$ or $m=\lceil n\gamma\rceil\ge2$, substituting $M=m$ gives at most $2m(m-1)(d+1)^2+Nn(m-2)\ell(d+2)$ calls, $HBR$ tape bits, charge at most $2\,\mathrm{units}\,P^2$ and the storage schedule in [§7](../manuscripts/execution.md#7-the-two-growth-laws). With $Q=440m^3$ the first stage-count term is $440^3m^{11}$. For fixed $\gamma$ and polynomially bounded original auxiliary inputs the two envelopes are exponential and polynomial in $n$ respectively. Dependence is on the numerical $K,Q$ and exponent $b$, which may be arbitrarily large. Preparation, memory, communication and evaluation of the oracle and finding the scale are external. The manuscript does not imply access from samples, finite precision decisions at exact equality, or impossibility for any other method. [W15](W15_screenpaper_01.md) treats quiet cells separately.

## Primary sources

* [Saad, Freer, Rinard and Mansinghka, §4, Algorithm 3, p. 5](https://arxiv.org/pdf/2003.03830#page=5) gives unbounded dyadic rejection followed by strict cumulative inversion. The cap, implicit block and adaptive mass calculation require the additional proof here.
* [Cesa-Bianchi, Mansour and Stoltz, §3, Lemma 2 and (6)–(7), pp. 8–9](https://arxiv.org/pdf/math/0602629#page=8) give the Prod potential comparison. The support, floor and two centered score estimates are additional steps.
* [Nipkow, §4, pp. 3–5](https://www.proof.cit.tum.de/~nipkow/pubs/aplas17.pdf#page=3) explains preserving sharing when moving from time counters to evaluation. [Cook and Reckhow, §4, Theorem 2(a), p. 361](https://www.cs.utoronto.ca/~sacook/homepage/rams.pdf#page=8) specifies distinct simulation bounds for logarithmic and constant RAM costs. Neither source certifies the compiled cost of this implementation.

## Independent diagnostics

These checks are attempts to falsify the algebra. They provide no numerical premise of any theorem. I ran the following blocks with Python 3.14.10 using only integers and exact fractions. All assertions passed.

<details>
<summary>Plateaus, strict inversion, convolution and capped rows</summary>

For the isolated prefix primitive use a law with mass one half at each extreme code and alternating extremal reply errors. I used $s=4,d=1,n=2,J=2$, outside the full accuracy budget. Every retained positive word is checked against direct weighting. All trial sequences at cap three are counted for totals one through sixteen.

```python
from fractions import Fraction as Fr
from collections import Counter
from itertools import product
from math import prod

for M in (2, 3, 4):
    C, L = 3**M, 3**(M-2)
    A = [0] + [8 - (-1)**j for j in range(1,C)] + [16]
    P = [x+2*j for j,x in enumerate(A)]
    c = [y-x for x,y in zip(P,P[1:])]
    assert min(c)==0 and sum(c)==16+2*C
    bins = {}
    for k in product(range(2),repeat=2):
        left = L*(3*(1+k[0])+k[1]+1)
        bins[k] = P[left+L]-P[left]
        for h in range(P[left], P[left+L]):
            l,r,bis = left,left+L,0
            while r-l>1:
                j=(l+r)//2
                if h<P[j]: r=j
                else: l=j
                bis+=1
            assert l==next(j for j in range(C) if P[j+1]>h)
            assert bis<=(L-1).bit_length()
    def ks(j):
        return (j//L//3-1,j//L%3-1)
    F=[Counter({(0,0):1})]
    for t in range(2):
        G=Counter()
        for a,k in product(F[t],bins):
            G[a[0]+k[0],a[1]+k[1]]+=F[t][a]*bins[k]
        F.append(G)
    def terminal(k):
        return M**2*2**k*3**(2-k)
    I={a:F[2][a]*min(map(terminal,a)) for a in F[2]}
    direct=Counter()
    for x in product(range(C),repeat=2):
        if not all(c[j] and min(ks(j))>=0 for j in x): continue
        a=tuple(map(sum,zip(*map(ks,x))))
        weight=prod(c[j] for j in x)*terminal(max(a))
        direct[a]+=weight
        y=Fr(I[a])
        for j,t in zip(x,(1,0)):
            k=ks(j)
            v=(a[0]-k[0],a[1]-k[1])
            y*=Fr(bins[k]*F[t][v],F[t+1][a])*Fr(c[j],bins[k])
            a=v
        assert y==weight
    assert all(direct[a]==I[a] for a in I)
    print(M,L,sum(I.values()),sum(c[j]==0 for j in range(C)))
for m in range(1,17):
    base=2**((m-1).bit_length())
    counts=Counter(next((x for x in trial if x<m),None)
                   for trial in product(range(base),repeat=3))
    assert counts[None]==(base-m)**3
    assert all(counts[j]*m==base**3-counts[None] for j in range(m))
```

Output columns are $M,L_0,T_\lambda$ and the number of zero slots.

```text
2 1 4624 4
3 3 44676 13
4 9 523328 40
```

</details>

<details>
<summary>Register, denominator and payout checks</summary>

I checked the powered search against an independent bracket of width $2^{-96}$ for the normal component. Both ends determine the same floor in every tested nonzero case. I fed the register all vectors of ternary entries, retained the old weights for each score, and used arbitrary positive small payout factors solely for the identity.

```python
from fractions import Fraction as Fr
from itertools import product
for M in [2,3,4]:
    Q,p,I=440*M**3,M+2,range(M)
    a=[1]*M
    u,v,acc=0,1,Fr(0)
    H=1<<96
    for t,b in enumerate(product(range(3), repeat=M),1):
        d=sum(a)
        X=[(M*(Q-1)*x+d)*z for x,z in zip(a,b)]
        S=sum(x**p for x in X)
        Y=sum(min(x,y) for x in b for y in b)-sum(b)
        ticks=[]
        for i in I:
            k,A=0,2*Q*b[i]
            for h in reversed(range((M*Q**2).bit_length())):
                j=k+2**h
                if Y and j*Y<=A and A**p*X[i]**(p*(p-1))<=(A-j*Y)**p*S**(p-1):
                    k=j
            if Y and b[i]:
                lo,hi=0,H
                target=Fr(X[i]**p,S)**(p-1)
                while hi-lo>1:
                    j=(hi+lo)//2
                    if Fr(j,H)**p<=target: lo=j
                    else: hi=j
                assert A*(H-hi)//(H*Y)==k==A*(H-lo)//(H*Y)
            else:
                assert k==0
            ticks.append(k)
        C=[M*(Q-1)*k+sum(ticks) for k in ticks]
        D=d*M*Q**2
        w=[Fr(x,d) for x in a]
        g=[Fr(x,M*Q**2) for x in C]
        acc+=sum(w[i]*g[i] for i in I)
        u,v=u*D+v*sum(a[i]*C[i] for i in I),v*D
        a=[a[i]*(M*M*Q**4+C[i]) for i in I]
        r=[w[i]*(1+g[i]/(M*Q**2)) for i in I]
        assert all(Fr(a[i],sum(a))==r[i]/sum(r) for i in I)
        assert Fr(u,v)==acc
        assert Fr(7*max(0,Q*u-44*t*v),2*13*t*Q*v)==Fr(7,26)*max(0,acc/t-Fr(44,Q))
        f=2*M*M*Q**4
        assert 0<sum(a)<=M*f**t and 0<v<=f**(t*(t+1)//2) and u<=t*M*Q*v
    print(M,t,u.bit_length(),v.bit_length())
```

Output columns are $M$, steps, numerator bits and denominator bits.

```text
2 9 2000 1999
3 27 20937 20935
4 81 207249 207246
```

</details>

<details>
<summary>Active parameters and counter checks</summary>

```python
for n,M,b,K in [(1,2,0,1),(3,4,12,17),(2,11,10000,3)]:
    Q=440*M**3
    bit=int.bit_length
    J=n*Q
    u=bit(Q)+(n+2)*bit(M)+n*b
    d=J*u
    h=M*bit(d+2)
    s=bit(6*n)+h+u
    B=1+n*(s+2+h)+n*d*bit(J+1)+(n+2)*bit(M)
    N=M*M*Q**3+2*K*Q**2
    H=N*(2*n+2)
    R=bit(K*H)
    U,V,q=(1+d)**2,(1+n*d)**2,M*(M-1)
    endpoints=2*q*U
    calls=endpoints+N*n*(M-2)*bit(d+2)
    slots=M*M*(3*U+(n+2)*V+1)+4*(n*d+1)+n+1
    setup=slots+2*M*M*n*V*U+4*(n*d+1)+n+s+M+2
    L=bit(2*M*M*Q**4)
    P=4*(M+2)**2*(L*(N+1)+B)+L*(N+1)**2+B+h+s+L+sum(map(bit,[J,N,R,slots]))+18
    mul=4*n*d+n+2+q*V
    add=q*V+M*M
    writes=q*(3*U+(n+1)*V)
    fixed=writes+2*q*n*V*U+mul+add+M+M+s+n+n*d+5
    assert fixed<=2*setup and 9<=P
    trial=6*M*M+12*M+27
    seek=bit(M*Q**2)*(trial+2)+5
    term=(M+1)*seek+M+4
    step=M*(2*term+12)+8
    assert step<=100*(M+1)**4*(bit(M*Q**2)+1)
    assert 2*K*Q**2<=N and K*H<2**R
    print(n,M,s,B,calls,P)
```

Output columns are $n,M,s,B$, call bound and $P$.

```text
1 2 53 760414 16058465284 1552635494057050473955272
3 4 163 284360467 50055525622333464 8298789856802406652802181013605
2 11 20425 985646217001 136473444449676291091420 50208139857193502631639551976117307196309
```

</details>

## Formal verification and outcome

The [source map](../manuscripts/execution.md#formal-record) agrees with the joint type at `c81c698eaee5d2941acabf8dfbf2e80e3dec0e4b0e632a7cc30af03a31f07127`. In particular [PathClaims](../../Statement/Resolution.lean#L21) supplies the actual charged program. An existential finite tree by itself would leave that step open. The command recorded in the log is

```sh
bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification
```

| Claims | Type and replay record | Audit |
| --- | --- | --- |
| W14-A–D, W14-P | [classification](../../Statement/Classification.lean#L28-L32), [Components and PathClaims](../../Statement/Resolution.lean#L15-L26), [first replay](../logs/classification-c81c698.log) | Lean 4.37.0-rc1 and Lean4Lean accepted, 55,477 declarations, only `propext`, `Classical.choice`, `Quot.sound`, exit 0. Coordinator repeat tracked in the [index](../VERIFICATION.md). |
| Earlier inputs and comparisons | [F1](../logs/clean-f1-9b2858b.log), [Synthesis](../logs/clean-synthesis-01d1a31.log), [Streaming](../logs/clean-streaming-e6d5475.log), [Computation](../logs/clean-computation-4639118.log) | The clean records show both kernels, the same axiom list and exit 0. Commands and revisions are in the [W14 table](W14_executionpaper_01.md#formal-verification). |

**Disposition.** Theorem 1 establishes the active-cell probability guarantee. Theorems 2 and 3 establish the charged execution and polynomial schedules. I accept all three at `607bd36`. [A27's qualifications](A27_coverage_01.md) remain in force. Independent final validation and the overall research decision belong to the coordinator.
