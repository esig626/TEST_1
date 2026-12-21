# V12 · Independent review of finite random tapes and simultaneous confidence

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V12_tapecheck_01 / V12 |
| Agent and date claimed | tapecheck, 2026-12-21 |
| Starting revision | e5922e0df6fa8b060692965d60e84e60836dad6eae56c43dc10c9a4625dc243d |
| Exact question and method | Review tapes.md at e5922e0 against the frozen questions, the verified law assertions and primary sources. |
| Dependencies and their verification status | W12, Computation 4639118, GapRecovery 722fa9d. |

**Verdict.** Accept [the revised manuscript](../manuscripts/tapes.md) at `d930a05b7aeccbd3c50b7553b018168b80c2761ee4f8e5c92b8b8dc85b9a7844` for its stated scope. The coordinator's clean repeat of Computation is separate. I have no unresolved mathematical objection.

## Claims

The following labels refer to existing verified declarations. My independent derivations below are checks on [W12](W12_tapepaper_01.md). The diagnostic examples establish no additional theorem.

| Claim ID | Quantifiers and reviewed conclusion | Label | Source |
| --- | --- | --- | --- |
| W12-I | Every positive cell with fixed §1 orders, exact endpoints, close replies on every pair and dyadic replies on distinct pairs. The four scaled rows reproduce the proposal at positive totals and fit the stated width. Every decoded product coordinate has the stated numerator bound. | proved | [Counts.Guarantees](../../Statement/CountsResult.lean#L13-L67), [Rounding](../../Statement/CountsRounding.lean#L84-L91), [SamplingClaims](../../Statement/ComputationBase.lean#L17-L116), [BudgetClaims](../../Statement/ComputationBase.lean#L156-L184) |
| W12-R | Positive row total, arbitrary prefix enumeration and natural cap, with width $\lceil\log_2T\rceil$. Every event on the accumulator has the retained mass bounds. For each $K\ge1$ the prescribed cap gives missing good mass at most $2/K$. | proved | [TapeClaims](../../Statement/ComputationBase.lean#L145-L155), [run_bound and failure](../../Statement/CapRun.lean#L18), [ArithmeticClaims](../../Statement/ComputationBase.lean#L118-L140), [finite_bits](../../Statement/FiniteBits.lean#L17) |
| W12-T | Every tree and cap admit the tape identities with actual selection frequencies. For each positive cell and $L\ge1$ one tree works at its designated cap for all tests, with charge at most $HBR$ and unconditional bad mass at most $2/K$. Silent cells admit a singleton zero report. | proved | [Tapes.Guarantees](../../Statement/Tapes.lean#L132-L156), [LawClaims and ExecutionClaims](../../Statement/Computation.lean#L19-L83), [silent](../../Statement/OutputCell.lean#L16) |
| W12-C | For any finite weights per cell choose measurable maps of one uniform variable before the bad subsets and reports. Fixed valid laws give simultaneous confidence. Any coupling satisfying the marginal outer bounds has rectangle tails and almost sure eventual avoidance across every column. | proved | [Coupling](../../Statement/AllCellsCouplingTests.lean#L20-L40), [Guarantees](../../Statement/AllCellsTests.lean#L130-L150) |
| W12-S | Under the same premises the confidence event gives all finite bounds and sample inclusions. On that event and almost surely both growth grids meet the stated asymptotic comparisons at every positive real rate. | proved | [Bounds, Samples, BothGrids](../../Statement/AllCellsTests.lean#L33-L150), [Tests](../../Statement/FourierTests.lean#L76) |
| W12-G | One fixed array gives success exponents $\gamma$ and $\gamma/2$ for risk and mixture complements on every exponential grid. On each linear grid any eventually valid lower bound in $[0,r]$ has complementary exponent zero. | proved | [Gap.limits](../../Statement/GapRates.lean#L69) and [Gap.recovery](../../Statement/GapRecovery.lean#L84) |

## Attempt history

| Date and revision | Step | Result |
| --- | --- | --- |
| 2026-12-21, `e5922e0` | Compared the five theorems, component definitions, source links, scalar comparison, primary references and logs. | In §4 the unrestricted tape identity followed a definition of $F$ using Theorem 2's formula. At $T>2^a$ that formula can fail for general trees. The estimator itself uses a sufficient width throughout. Requested an explicit general definition and a clarification of the bit counter. |
| 2026-12-21, `d930a05` | Rechecked the diff, [general weights](../../Statement/RandomTree.lean#L25-L26), [counter and recursion](../../Statement/Tapes.lean#L18-L48), [estimator row](../../Statement/BitRealization.lean#L16) and the downstream test and event transfer. | Corrected. The new paragraph uses actual tape multiplicities for the general identity and reserves the retention formula for the estimator's widths. The charge now refers explicitly to `Tree.run`. The mathematical results and Lean sources are unchanged. |

## Independent audit

### Objective, inputs and integer law

The [frozen rule and objective](../../Statement.lean#L28-L75) have one pointwise normalized rule with the truth in the second argument of `alpha`. The tape randomizes evaluation of the bound. It has no role in defining the optimization over decision rules. The full [mixture expression](../../Statement.lean#L87-L118) in §1 preserves the common weights, both independently optimized directions inside each label, the open lower endpoint of the candidate error interval and the extended values for infinite divergence. Approval quantifies an experiment and dominator with the same $n,M,r,B_{\rm mix}$ through [Cell](../../Statement/FourierTests.lean#L39) and [Approved](../../Statement/ScorePrecision.lean#L12). [The power identity](../../Statement/PowerFourierTransform.lean#L176-L180) justifies the displayed witness value. The theorem does not identify it with a given input experiment's score.

A version change of a one-observation density on a null set leaves every prefix probability unchanged. I checked the zero digit, threshold equalities, arbitrary order and the range $0\le j\le C$ in `Prefix.close`. Any adjacent errors contribute at worst $-2$ ticks, so $c_l\ge2^s(F_{l+1}-F_l)$, even at the two endpoints. Summing leaves $2^s+2C$. An interval row telescopes with clamped endpoint indices, including $l=r$. Clipping to $[0,1]$ and rounding to the nearest tick needs one additional bit in the interior. Diagonal replies can be real. Their proposal weight is zero, eliminating any need for an integer denominator on that orientation.

For the table I checked the predecessor guard in [Convolution](../../Statement/Convolution.lean), since truncated natural subtraction alone would count invalid transitions. At each stage, total retained count is at most $D^m$. On any surviving word the endpoint integer is the table count times $M^nJ^h(J+1)^{nd-h}$, bounded after summation by $WM^n$. A selected increment and slot together contribute
$$
\frac{g_kU_m(z-k)}{U_{m+1}(z)}\frac{c_l}{g_k}
=\frac{c_lU_m(z-k)}{U_{m+1}(z)}.
$$
These factors telescope all the way to $U_0(0)=1$. Multiplying by $V_\lambda(z)/T_\lambda$ and $T_\lambda/(2WA')$ gives exactly the §2 mass divided by $A'$. A zero count never reaches a denominator. No symmetry between orientations is used. The per-coordinate bound extends to discarded words by testing that coordinate's digits separately. Substitution of $D\le2^{s+2+M\ell(d+2)}$ into $2WM^{n+2}$ verifies $B$ including its initial bit.

### Ideal estimator, caps and terminal reports

I matched the [ideal theorem](../manuscripts/sampling.md) against `ArithmeticClaims`, including the fixed replies, $Q=440M^3$, horizon $N=Q^2(M^2Q+2K)$, smoothing before gain computation, tick bound $MQ^2$, pull after truncation, old-weight average and step size $\eta^2/M$. The [predicate](../../Statement/SamplingRisk.lean#L13) acts on $x/N$, and [corrected](../../Statement/OutputCell.lean#L14) uses the same $44\eta A'$ subtraction. This allows the terminal test to be defined without any computational test for approval.

With $U=2^a\ge T>0$, a fixed accepted ticket has $\sum_{j=0}^{R-1}(U-T)^jU^{R-1-j}$ preimages. Multiplication by $T$ gives $U^R-(U-T)^R$. The empty sum covers cap zero, including $U=T=1$. The half-open lookup selects the first upper prefix strictly exceeding the ticket. At each bisection the number of candidate slots is at most the ceiling of half the previous number, so the interior probe bound counts no total query. The estimator width satisfies $U<2T$. Each completed path retains its ideal weight times the product of its own survival factors. Counting the pair, endpoint and two draws per letter gives $H=N(2n+2)$. Thus the lost good mass is bounded by $1/K+H2^{-R}$ using the ideal error and Bernoulli's inequality. The chosen $R=\ell(KH)$ is sufficient even when $KH$ is a power of two. A generic $K\le2$ can yield a vacuous bound. At the array budget $K\ge24$.

For the general tree, each used width-$a$ tape has $2^{(B-a)R}$ extensions. Conditional on a fixed first block, every suffix remains equiprobable, including unused suffixes at a leaf. Averaging yields `Tree.capped` with [subLaw](../../Statement/RandomTree.lean#L25), for every signed real test extended by zero. Subtracting $h(\bot)$ handles an arbitrary failure payoff. With counts $(1,1,1)$, $a=R=1$, the actual subweights are $(1/2,1/2,0)$, while incorrectly extending Theorem 2's formula would yield $(1/2,1/2,1/2)$. The revision explicitly excludes this inference. The ideal comparison separately needs the width inequalities and test range. At $T=1,a=2,R=1$ the failure probability $3/4$ would exceed $2^{-R}$.

[The realization proof](../../Statement/BitRun.lean#L13) attaches continuations only on positive branches, using dummy leaves elsewhere. At the prescribed cap a single tree realizes all terminal tests. Neither an identity of all internal histories nor a common tree for every cap is required. The [bad set](../../Statement/OutputReport.lean#L31-L53) is formed before replacing failure by numerical zero. Its indicator has value one on failure. Constant subtraction leaves $-\mathbf1_{\rm ok}$ on completed outputs, so the probability is $1-F(\mathbf1_{\rm ok})$, even for duplicate accumulators. At a silent cell [no_pair](../../Statement/SamplingScale.lean#L35) supplies the zero risk and approved zero separately from the positive algorithm. Zero detection from approximate replies is outside this proof.

### Array and event transfer

The partition proof uses measurable half-open intervals and empty intervals at zero weights. All finite subsets have the stated probabilities. The common variable selects a whole tape index in each positive cell. A bijection transports uniformity of all bits within a tape. No independence across cells is needed. The separate per-cell and array conjuncts compose by selecting a witness for each fixed admissible cell and padding invalid cells with singletons. The maps precede the choices of bad subsets and reports, but the confidence event can depend on them. Interchanging these quantifiers would fail since every singleton in a sufficiently long uniform vector could be designated bad.

For outer failure bounds the two sums telescope to $1/(L d_0 e_0)$. A measurable hull at $(1,2)$ gives $G$. The exception to eventual success lies in every rectangle tail with $e_0=2$, hence is outer null. The cutoff is uniform over $M\ge2$. There is no need to union over real rates, and a finite early failure is permitted almost surely. A different report at a shared cell for each rate would violate the fixed-array premise.

With $S=1-r\ge1/M$, the loss $r/(4M)$ is bounded by both $r\sqrt S/4$ and $S/4$. The Fourier margin therefore preserves the square-root guarantee and gives $1-y\le9S/4$. The linear coefficient $c_M\ge5/8$ and the square-root comparisons give exactly the two chains and their additional threshold tests. The threshold gaps are $(1-c_M)\varepsilon$ and $\min((1-c_M)(1-\varepsilon),5\varepsilon/4)$. Taking all later valid indices, including the current one, preserves inclusion. The chains may leave undecided cells. Neither empty sets nor isolated sizes require monotonicity.

### Primary references

* [Saad, Freer, Rinard and Mansinghka, §4, Algorithm 3, p. 5](https://arxiv.org/pdf/2003.03830#page=5) use the same dyadic ticket and strict upper prefix under unlimited retries. The finite failure count follows by truncating those trials.
* [Vákár and Ong, §10, Lemmas 5–6, p. 29](https://arxiv.org/pdf/1810.01837v2#page=29) give the kernel randomization theorem and subprobability extension. The finite realization is a special case. Their standard Borel condition concerns the target indices, without restricting the observations here.
* [Howard, Ramdas, McAuliffe and Sekhon, Appendix A.1, (46) and the following paragraph, p. 26](https://arxiv.org/pdf/1810.08240#page=26) allocate summable probabilities and restrict the sum for a tail. The two-index rectangular telescoping here is an elementary separate application of subadditivity.
* [Bagnall, Stewart and Banerjee, Lemma 3.6 and Theorems 3.8–3.9, p. 10](https://arxiv.org/pdf/2211.06747#page=10) verify uniform draws and preservation of expectations by replacing biased choices with fair ones, allowing infinite executions. The finite charge, retained failure atom and minimax transfer are additional features of this application. None of these comparisons establishes priority.

### Independent exact diagnostics

The manuscript uses no numerical evidence. My checks below use Python 3.14.10 with integer and rational arithmetic, exit 0. The first test enumerates all padded tapes for a tree with a successful early leaf on one side and row $(0,1,2)$ on the other. The output gives the cap, counts, largest charge and signed expectation. At cap one the conditional probability of output one is $4/14=2/7$, compared with $1/3$ under ideal draws. A legitimate zero must be counted separately from failure. The last width test prints the two reachable indices out of three.

The second test uses synthetic low-precision rows to compare the table and backward law with direct enumeration at every positive word. It tests the algebra of Theorem 1 independently of the much larger §1 accuracy budget. Reversing order and changing reply errors yields distinct totals across orientations. It prints each $T_\lambda$, then $A'$ and $2WA'$. The last checks reproduce [A16](A16_execution_01.md#independent-exact-diagnostics) for both actual parameter choices in the order $K,d,s,N,H,B,R,HBR$ and the sum on the $5$ by $7$ rectangle at $L=3$.

```bash
python3 -B - <<'PY'
from collections import Counter
from itertools import product
from fractions import Fraction as F

def pick(row,a,tape):
    for r,bits in enumerate(tape,1):
        t=bits%(1<<a)
        for i,w in enumerate(row):
            if t<w:
                return i,r*a
            t-=w
    return None,len(tape)*a

for R in range(3):
    counts=Counter()
    most=0
    for tape in product(range(4),repeat=2*R):
        y,c=pick([1,1],1,tape[:R])
        if y==1:
            j,k=pick([0,1,2],2,tape[R:])
            y=None if j is None else j-1
            c+=k
        counts[y]+=1
        most=max(most,c)
    T=2**(4*R)
    q=F(1)-F(1,4)**R
    p0=F(int(R>0),2)+q/6
    p1=q/3
    assert [F(counts[k],T) for k in [0,1,None]]==[p0,p1,1-p0-p1]
    assert pick([0,1],0,[3]*R)==(1 if R else None,0)
    h={None:-3,0:5,1:-2}
    assert F(sum(h[k]*v for k,v in counts.items()),T)==-3+8*p0+p1
    print(R,counts,most,-3+8*p0+p1)
print([pick([1,1,1],1,[t])[0] for t in range(2)])


# n=2, M=3, J=d=1, s=3
slots=list(product(range(3),repeat=3))
masses={(0,0,0):4,(2,2,0):2,(0,0,1):2}
A=F(0)
for i,j in product(range(3),repeat=2):
    if i==j:
        continue
    order=slots if i<j else slots[::-1]
    def answer(k):
        t=sum(masses.get(z,0) for z in order[:k])
        return t if k in [0,27] else max(0,min(8,t+(-1)**(k+(i>j))))
    p=[answer(k)+2*k for k in range(28)]
    c={z:p[k+1]-p[k] for k,z in enumerate(order)}
    assert min(c.values())==0 and sum(c.values())==62
    bins={z:(z[i]-1,z[j]-1) for z in order if z[i]*z[j]}
    g=Counter()
    for z,b in bins.items():
        g[b]+=c[z]
    u=Counter()
    for (a,b),(d,e) in product(g,repeat=2):
        u[a+d,b+e]+=g[a,b]*g[d,e]
    v={s:w*9*2**(2-max(s)) for s,w in u.items()}
    total=sum(v.values())
    W=62**2*4
    M=[F(0),F(3),F(3,2)]
    direct=F(0)
    for x,y in product(order,repeat=2):
        z=[M[a]*M[b] for a,b in zip(x,y)]
        mass=F(c[x]*c[y],62**2)*min(z[i],z[j])
        direct+=mass
        assert all((4*t).denominator==1 and 4*t<=36 for t in z)
        if mass:
            b,e=bins[x],bins[y]
            s=tuple(a+d for a,d in zip(b,e))
            law=F(v[s],total)*F(g[b]*g[e],u[s])*F(c[x],g[b])*F(c[y],g[e])
            assert law*F(total,W)==mass
    assert total==W*direct
    A+=direct/2
    print(i,j,total)
print(A,2*W*A)

for n,m,b,L in [(1,2,0,1),(3,7,11,9)]:
    bits=int.bit_length
    Q=440*m**3
    J=n*Q
    u=bits(Q)+(n+2)*bits(m)+b*n
    d=J*u
    s=bits(6*n)+m*bits(d+2)+u
    K=2*L*n*(n+1)*m*(m+1)
    N=Q**2*(m*m*Q+2*K)
    H=2*(n+1)*N
    R=bits(K*H)
    B=1+n*(s+2+m*bits(d+2)+d*bits(J+1))+(n+2)*bits(m)
    assert K*H<2**R
    print(K,d,s,N,H,B,R,H*B*R)
print(sum(F(1,3*n*(n+1)*m*(m+1)) for n in range(1,6) for m in range(2,9)))
PY
```

```text
0 Counter({None: 1}) 0 -3
1 Counter({0: 10, 1: 4, None: 2}) 3 9/4
2 Counter({0: 168, 1: 80, None: 8}) 5 41/16
[0, 1]
0 1 9801
0 2 8577
1 0 10089
1 2 8577
2 0 9576
2 1 9576
14049/7688 56196
24 63360 53 175051571200 700206284800 760414 44 23427653121395916800
12096 29882160 246 168987618743820800 1351900949950566400 1703284405 74 170397713581505909982737408000
35/324
```

## Tightness and cost

These conclusions use W12-S on the simultaneous confidence event for finite claims and also almost surely for limiting claims. Write $m_E=\lceil e^{n\gamma}\rceil$ and $m_D=\lceil n\gamma\rceil$. Each asymptotic entry applies at every $\gamma>0$.

| Test | Full mixture versus risk | Tape score versus mixture and risk |
| --- | --- | --- |
| All finite cells | $1-\sqrt{1-r}\le B_{\rm mix}\le r$ deterministically | Same with $y$ on $G$. Directly $1-\sqrt{1-B_{\rm mix}}\le y\le 1-(1-B_{\rm mix})^2$. |
| Error exponents | Both lower and upper limits equal risk's on $m_E$ and on $m_D$. | Both match risk and mixture on $m_E$ and on $m_D$. Zeros agree exactly on approved cells. Positive errors give a difference at most $\log(2)/n$. |
| Success exponents | W12-G gives a factor-two loss on $m_E$ for one array. Both limits vanish on $m_D$. | Both limits equal those of $1-r$ on $m_E$ by the $\log(9/4)/n$ bound. Both vanish on $m_D$. |
| Rates giving each endpoint | Both sets and their boundary memberships agree with risk's separately for $m_E$ and $m_D$. | The same sets and boundaries agree on each path. Since $0\le r-y\le1-c_M\to0$, all real limits and failures of convergence are preserved on both paths. |

Use the [parameter formulas](../manuscripts/tapes.md#inputs-and-parameters) at $(n,m,b_m,L)$ with a supplied positive witness. Put $C_m=(d_m+2)^m$, $P_m=(n+1)(nd_m+1)^2$ and $A_m=H_mB_mR_m$. The cost claims are exact parameter substitutions.

| Quantity | General cell | Exponential path | Linear path |
| --- | --- | --- | --- |
| One-observation prefix input and table | $C_M$ slots in each of $M^2$ orders, $P_M$ positions per distinct pair | $C_{m_E}$ slots per order, $P_{m_E}$ positions per pair | $C_{m_D}$ slots per order, $P_{m_D}$ positions per pair |
| Optimization | $M$ nonnegative weights with one sum constraint, $N_M$ stages | $m_E$ weights, first stage-count term $440^3m_E^{11}$ | $m_D$ weights, first term $440^3m_D^{11}$ |
| Required accuracy and tape charge | $2^{-s_M}$ and $A_M$ | $2^{-s_{m_E}}$ and $A_{m_E}$ | $2^{-s_{m_D}}$ and $A_{m_D}$ |

The raw-reply rounding route needs an extra bit. There is no bound here on obtaining the overlap decision or the integrals, counting the efficient calls, computing the tree, total arithmetic work or memory. In particular $2^{A_m}$ counts tapes. The construction does not require materializing that law. The literal alphabet grows with $n$ even at fixed $M$. A scale exponent can be arbitrarily large.

## Impossibility and recovery

Only the comparison to the [scalar mixture](../manuscripts/mixture-gap.md) is negative. Even a common table of optimized values can accompany different exponential success exponents. The estimator takes additional information about joint one-observation density vectors. Its conditional guarantee establishes no general lower bound on other oracle models.

## Formal verification

I checked the frozen hashes with `sha256sum -c FROZEN.sha256` and compared the cited Lean sources at the recorded revisions with the manuscript versions. [The source map](../manuscripts/tapes.md#formal-record) distinguishes the joint types and their component proofs. I inspected the logs below. I launched no Lean jobs. The [pinned environment](../ENVIRONMENT.md) uses Lean 4.37.0-rc1, bundled Lean4Lean and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Both logged transitive axiom lists consist of `propext`, `Classical.choice` and `Quot.sound`.

| Claims and exact type | Source, module and declaration | Reproduction command | Existing evidence | Independent reviewer |
| --- | --- | --- | --- | --- |
| W12-I/R/T/C/S [joint type](../../Statement/Computation.lean#L87-L98) and [base types](../../Statement/ComputationBase.lean#L17-L192) | `46391183f3f36a29d6eaf2aac7d5a4d5a622d1634e93b7ec46aabc2cf3bf55a0`, `Statement.Computation`, `MinimaxTesting.computation` | `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` | [Lean and Lean4Lean passed, 54,626 declarations, exit 0](../logs/computation-4639118.log) | tapecheck |
| W12-G [joint type](../../Statement/GapRecovery.lean#L84) | `722fa9d6189265c2eae6b7b4b1d065931afb326a613cb598daa33fc8139383af`, `Statement.GapRecovery`, `MinimaxTesting.Gap.recovery` | `bash scripts/verify.sh theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` | [Lean and Lean4Lean passed, 34,401 declarations, exit 0](../logs/gap-722fa9d.log), [clean repeat passed](../logs/clean-gap-722fa9d.log) | tapecheck |

## Outcome

The scope issue is resolved at `d930a05`. Accept W12 for the integer, tape and confidence results above. The coordinator owns the clean validation check. The [remaining avenues](../BOARD.md#research-avenues) include stronger accuracy for the particular input experiment and explicit execution costs. This review does not close the full brief.
