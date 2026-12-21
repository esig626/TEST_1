# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A27_coverage_01 / A27 |
| Agent and date claimed | coverage, 2026-12-21 |
| Starting revision | ace2e966b2b155d3f721065a7ac82b0cefdd135b9cfd1f024ae7f94a78fc2f9a |
| Exact question and method | Attempt to refute the end-to-end computational interpretation. Trace access, precision, overheads, memory and randomness to the Lean targets and the actual brief. |
| Dependencies and their verification status | W1–12 replayed once or more. Classification at c81c698 compiled. Verification pending. |

## Claims and history

I reviewed the [brief](../BRIEF.md) against the [frozen problem](../../Statement.lean), existing results and the [joint export](../../Statement/Classification.lean) at `c81c698`. The assignment was published at `c9226a8`. This review adds no theorem to the verification queue. The classifications below separate earlier replayed statements from the pending export and my own deductions.

| Claim | Label | Scope |
| --- | --- | --- |
| A27-F | proved | [W1](../manuscripts/mixture.md), [W3](../manuscripts/mixture-gap.md), [W4](../manuscripts/fourier.md) give the finite comparisons, the success obstruction for the scalar table and both grids, in their exact replayed scopes. |
| A27-N | proved | The three independent query restrictions in [W5](../manuscripts/precision.md), [W8](../manuscripts/exact-queries.md) and [W10](../manuscripts/query-cost.md) have the quantifiers given below. |
| A27-P | sketch | T27–40 and R3–4 at `c81c698`. I found no counterexample to the exported quantified statements. Joint replay pending. |
| A27-C | sketch | Indexed implementation and growth estimates inferred from those schedules. The original exponential projections in [A21](A21_costview_01.md) and [A24](A24_chargeaudit_01.md) missed a summand. I reported the discrepancy and rechecked the revised projections at `68d2f35`. No change to the Lean definitions is needed. |
| A27-D | sketch | Reduction between oracle conventions and adversarial pilot checks below. These are review arguments outside the exact replayed statements. |

## Tests and analytical size

Write $r=e_n^\star$, $S=1-r$, $B_*$ for the optimized mixture, $T$ for the order $M+2$ Fourier converse and $y$ for the numerical output. Keep one array of experiments fixed before varying the positive real rate or either growth law. Spaces and laws may vary by cell. In particular two paths visiting a cell use the same experiment. Only $n>0,M\ge2$ are relevant.

| Test | Full mixture | Fourier expression and numerical implication |
| --- | --- | --- |
| Finite | $1-\sqrt S\le B_*\le r$ with the entire shared mixture, label-specific suprema and both divergence conventions. | The same bracket holds for $T$. On the strong numerical event it holds for $y$. Each is between $1-\sqrt{1-B_*}$ and $1-(1-B_*)^2$. A quiet positive cell in free mode can fail the lower comparison. |
| Error exponent | The extended liminf and limsup equal those for $r$ on both grids since $r/2\le B_*\le r$. | Both limits agree for $T$ on both grids. Eventual numerical validity suffices on either grid, including quiet cells by the truncation argument below. |
| Success exponent | $S\le1-B_*\le\sqrt S$. W3 realizes exponents $\gamma$ and $\gamma/2$ for $S$ and $1-B_*$ on the exponential grid. Both linear limits are zero. | $S\le1-T\le2S$. On strong cells $S\le1-y\le9S/4$. On quiet cells $1-y=1\le2S$. Thus both extended success limits agree with the true ones on either grid. |
| Reliable and strong-converse rates | Both endpoint sets coincide with those of $r$ in each regime, including boundaries. | Every real limit and failure of convergence agree on both paths for $T$ and for eventually valid reports. No interval assumption enters. |

For A27-F, at every weight the norm dominates the maximum and is bounded by the maximum times $M^{1/(M+2)}$. The sum integrates to one. Interpolation improves the upper bound on optimized success to $S^{1-1/(M+2)}$. The tangent at one yields $0\le r-T\le r/(M+2)$. The extra margin $r\sqrt S/4$ absorbs $r/(4M)$ because $S\ge1/M$. These arguments use the attained dual in the proof. The formula itself uses a single parameterized integral on one observation, involving the joint vector of $M$ densities, and two Euclidean integrations of dimension $M$. The cutoff and dot products require sums of $M$ terms. The simplex has $M$ coordinates, $M$ inequalities and one equality, with two further scalar optimization variables. The exponent $n$ in the characteristic function power is a parameter of the formula. Evaluating a scalar power by repeated squaring would take $O(\log(n+1))$ multiplications. The continuum of frequencies precludes reading the integral count as a finite number of scalar probes.

For exact closed thresholds the separate [order transform](../../Statement/OrderFourier.lean) varies one integer $k\ge0$. Its score $T_k$ satisfies $a_kr\le T_k\le r$ with $a_k=1-1/(k+2)$. Consequently $r\le\varepsilon$ iff every $T_k\le\varepsilon$, and $r\ge1-\varepsilon$ iff every $T_k\ge a_k(1-\varepsilon)$. This uses countably many tests, with no bounded stopping claim. The single order in W4 already supplies [finite enclosures](../../Statement/FourierTests.lean) with score gaps $\varepsilon/(M+2)$ and $\min((1-\varepsilon)/(M+2),\varepsilon)$. Take qualifying sets over valid $n$ first and separately require membership at every later valid index for permanent guarantees. Minima exist for nonempty sets. Empty sets and spacing between indices cannot be settled from a score gap alone. Under the [grid criterion](../../Statement/RateIntervals.lean), the intervals are open on the left, closed on the right, and the tolerance tests are eventual for every reciprocal integer. Infinite predicates and ceiling boundary decisions for arbitrary real $\gamma$ are analytical statements. The program takes integer $n,M$.

## Access, precision and scope of the numerical result

1. [Joint.access](../../Statement/JointAccess.lean) supplies mathematical witnesses for every experiment. With $\mu=M^{-1}\sum_iR_i$ and $f_i=dR_i/d\mu$, request $a_{ij}=\int\min(f_i,f_j)\,d\mu$ for each ordered off-diagonal pair. For the numerical interpretation use bounded dyadic replies at absolute tolerance $2^{-b}$. The predicate `Reading` itself allows arbitrary real approximations. On the active branch [Pilot.Replies](../../Statement/PilotProgram.lean) requires fixed approximations to the one-draw CDF of the joint density code in each pair order, endpoints exact. Off-diagonal answers use bounded dyadic numerators with denominator $2^s$ and error at most $2^{-s}$. The specification includes closeness on the diagonal. The evaluator skips diagonal entries and they can be filled by the mathematical CDF. An integer answer is supplied directly. Recovering it by exact comparison of approximate real names would need another assumption.
2. The CDF event uses all $M$ densities of **one** observation. Compare each with $M(J/(J+1))^k$, stopping at the first qualifying level $0\le k\le d$, else encode zero. Equality matters at atoms. Place the chosen pair first, compare the radix code to the requested index. This event can be specified using $O(M(d+1))$ threshold tests and a digit comparison, with no sum over codewords. The integral, densities and exact event predicates are external operations in this model. Their time, memory and any preparation costs must be added separately. The theorem supplies no rate for computing these from samples, arbitrary names of measures or characteristic-function samples alone.
3. Under [Joint.Promise](../../Statement/JointDecision.lean) at $b_0$, either all distinct pairs have zero overlap or some pair has overlap at least $2^{-b_0}$. Set $b=b_0+2$. A zero pair has reply at most one mesh unit. A witnessing pair has reply at least three. Comparing each numerator with two thus selects the correct branch, including equality. No witnessing pair needs to be provided. A suitable finite $b_0$ exists per cell, from any positive overlap when there is one. It can be arbitrarily large at fixed $n,M$. This assertion of existence supplies neither a uniform computable scale nor a free zero test. A separate exact zero flag would allow refinement on positive inputs until a reply exceeds two mesh units. The latter is an optional observation, outside the fixed-budget export.
4. Without this promise take $b=\ell(4M)+n^2+s_0$, $\ell(x)=1+\lfloor\log_2 x\rfloor$ for positive integers. A high reply certifies $a_{ij}\ge2^{-b}$. On quiet cells every overlap is at most $3\cdot2^{-b}$ and [Pilot.screen](../../Statement/PilotScreen.lean) gives $r<2^{-n^2-s_0}$. A common atom of mass $3\cdot2^{-b}$ and otherwise label-specific symbols give $r=(1-1/M)(3\cdot2^{-b})^n>0$. All pilot replies may equal $2\cdot2^{-b}$, which forces the zero report. This defeats uniform finite relative precision for this mode. For $2^{-s_0}\le\min(\varepsilon,1-\varepsilon)$ the quiet branch settles both requested sample comparisons. It cannot be silently substituted into the strong finite sample theorem.
5. For $Q\ge440M^3$, [Direct](../../Statement/JointLaw.lean) on the strong event concerns the supplied experiment's actual score at its mean law. The loss is at most $\min(110M^2 r/Q,220M^2 T/Q,r/(4M))$. The first constant follows from bounding the objective error by $22A/Q$, then subtracting $44A'/Q$, with $A/2\le A'\le2A$ for the pair proposal masses and $A\le M^2r$. The identity of this score matters since [Approved](../../Statement/ScorePrecision.lean) alone permits an existential witness. For relative tolerance $\xi>0$ one can take $Q\ge\max(440M^3,\lceil220M^2/\xi\rceil)$. The cost is polynomial in numerical $Q,K$ and can be exponential in their bit lengths.
6. [Delivered](../../Statement/PathDelivery.lean) supplies a good subset of uniform fair tapes with failure probability at most $2/K$. It counts rejection as failure and places no accuracy requirement on the other bad tapes. An output fraction alone does not certify membership. [JointGrid](../../Statement/JointGrid.lean) uses $K=2Ln(n+1)M(M+1)$ for integer $L>0$. The complement of the union of failures has probability at least $1-1/(2L)$ by telescoping. The tail from row $m$ has failure probability at most $1/(2Lm)$. Thus almost surely only finitely many rows can contain any failure. The data and reply functions are fixed before the tapes. The all-cell conclusion precedes the choice of real rate. `JointGrid` is stated with an existing coupling and a supplied certified array. [DecisionClaims](../../Statement/Resolution.lean) gives the cell certifications to instantiate it. Independence across cells is unnecessary. Generating all cells in finite time is outside the claim.
7. At quiet cells replacing $r$ by zero changes the error exponent to infinity only where the original exponent is at least $n\log 2$. Truncating at any fixed level therefore leaves every sufficiently late such exponent unchanged. Elsewhere the constant factors preserve both extended limits, including exact zeros. As $M\to\infty$ the strong-cell gap $r-y\le r/(M+2)+r/(4M)$ vanishes on both paths, and the quiet-cell gap vanishes as well. This proves the indicated transfer independently of any uniformity of the ceiling asymptotics in $\gamma$.

## Path costs and memory

All counts here are per cell, excluding computation internal to the one-observation oracle. In [ResourceShape](../../Statement/ResourceShape.lean) set

$$
J=nQ,\quad u=\ell(Q)+(n+2)\ell(M)+bn,\quad d=Ju,\quad
h=M\ell(d+2),\quad s=\ell(6n)+h+u .
$$

There are $C=(d+2)^M$ possible one-letter codes. The corrected integer CDF is $A_j+2j$ with total $D=2^s+2C$. It remains monotone when two consecutive errors have opposite signs of full magnitude. A pair with $a_{ij}\ge 2^{-b}$ gives a product overlap floor $2^{-bn}$ by the product of pointwise minima. Since $M^{n+2}2^{-u}\le2^{-bn}/Q$ and $6nC2^{-s}\le2^{-u}$, the exponential alphabet size costs bits of input accuracy. It does not force a table of length $C$ in this access model.

* Let $q=M(M-1)$, $U=(d+1)^2$, $V=(nd+1)^2$. For each ordered pair, each retained increment fixes two leading digits and occupies an interval of length $(d+2)^{M-2}$. Cache its endpoints once. Store $3U$ integers for both endpoints and differences, $(n+1)V$ for chronological convolutions, $V$ for terminal weights and one pair total. The incremental row is the sum of the previous row translated by each increment, weighted by the corresponding difference. Terminal factors use the larger of the two accumulated exponents because the base is below one. These steps depend on the two-dimensional state. They use $2qU$ prefix queries and $qnVU$ forward summands. [Table.Assembly](../../Statement/TableAssembly.lean) also counts common powers, terminal products and sums.
* Each draw uses short rows of lengths $M^2,V$ and up to $n$ of length $U$. A summand requires a bounded number of array reads, guards and arithmetic operations. Two readings of the total and all midpoint prefixes, even recomputed, use at most $v(2+\ell(v))$ summands on a short row of length $v$. Each retained letter needs at most $(M-2)\ell(d+2)$ further requests by [interval search](../../Statement/Interval.lean). This becomes zero at $M=2$. After sampling one word, divide and take remainders to recover **all** $M$ digits per letter, then multiply the component factors. [Radix](../../Statement/RadixCost.lean) and [Register](../../Statement/Registers.lean) bound the decoding and integer gain comparisons, including powers and recomputed sums. The $M$-coordinate update runs for at most $N=M^2Q^3+2KQ^2$ stages. Thus the CDF budget is $2qU+Nn(M-2)\ell(d+2)$. The use of words of $n$ simulated codes is explicit. The program evaluates no product-space law integral, optimized mixture, risk, dense proposal expectation or sum over tapes.
* Reserve $HBR$ fair bits for $H=(2n+2)N$, $R=\ell(KH)$ and $B=1+(s+2+h)n+\ell(J+1)nd+\ell(M)(n+2)$. A bound by $2^B$ permits **$B+1$** stored bits. A random integer below that bound needs at most $B$ random bits per trial. Neither coupling indices nor the cardinal $2^{HBR}$ need be computed. [PathCounter](../../Statement/PathCounter.lean) follows a single visited branch including charges on failed rows. [PathCharge](../../Statement/PathCharge.lean) uses a shared assembly and the returned fraction needs eight multiplications and one truncated subtraction on completion.
* Let $P=$ `operandBits`. [Billed](../../Statement/PathCharge.lean) bounds calls, scheduled units and their product with $P^2$. [Measured](../../Statement/ResourceBounds.lean) bounds slots and proves polynomial growth of the [resource functions](../../Statement/ResourceSchedule.lean), including `store`. No peak-allocation trace or compiled instruction semantics occurs in those types. Use an indexed implementation with preallocated shared arrays, arithmetic indexing, reused scratch space, a cursor on the padded tape, one current word, current and next vectors and a running unreduced numerator and denominator. Cache the radix block length and common scalars. The decoder may recompute the power for each coordinate. Retain only active traces or their counters. Build the prepared arrays once. Never construct an exhaustive CDF table or a tree of continuations. The register bounds cover every visited prefix by induction even if a later draw fails. Indexing, guards, endpoint corrections, comparisons, writes and trial conversions need a bounded number of operations on $O(P)$ bits per charged item or a linear scan of its bits. Schedule parameters use fixed arithmetic formulas and binary lengths. Schoolbook multiplication and division permit $O(P^2)$ work per such item with linear scratch space. With this layout the projected bit work is $O(\mathrm{units}\,P^2)$ and memory is
$$
O\big((\mathrm{slots}+n(h+2)+M+U+V+N+1)P+HBR\big),\qquad
\mathrm{slots}=M^2(3U+(n+2)V+1)+4(nd+1)+n+1 .
$$
  Add the pilot separately with at most $q$ overlap calls and $O(M^2(b+2))$ bit work for reading and testing pilot numerators. Allow an additional $O(M^2\ell(M))$ bits for transmitting the ordered pair indices. Pilot state can be streamed. The external evaluator's memory and preparation costs are separate. These are implementation estimates. The formal counters alone have no implication about evaluation order or allocation of a particular Lean runtime.

### Growth correction

Use fixed $L,s_0$ and $Q=440M^3$ on the free simultaneous schedule, $E=\lceil e^{n\gamma}\rceil$ and $F=\lceil n\gamma\rceil\ge2$ for fixed $\gamma>0$. These upper orders also hold for fixed $b_0$. For a varying floor use the original formulas with $b=b_0+2$. General polynomial growth follows from `Poly size allBudgets` with the substitutions in [ResourceShape](../../Statement/ResourceShape.lean).

| Quantity | Exponential | Linear |
| --- | --- | --- |
| Formula at order $M+2$ | One single-observation integral family, two $E$-dimensional integrals | One single-observation integral family, two $F$-dimensional integrals |
| Weight coordinates, simplex constraints, extra scalars | $E,E+1,2$ | $F,F+1,2$ |
| Pilot calls | $O(E^2)$ | $O_\gamma(n^2)$ |
| CDF calls | $O_\gamma(n^2E^{12})$ | $O_\gamma(n^{16})$ |
| CDF fractional bits | $O_\gamma(nE)$ | $O_\gamma(n^3)$ |
| Tape bits | $O_\gamma(n^8 E^{14})$ | $O_\gamma(n^{20}\log^2 n)$ |
| Projected work | $O_\gamma(n^3 E^{66})$ | $O_\gamma(n^{77}\log^2 n)$ |
| Projected memory | $O_\gamma(n E^{33})$ | $O_\gamma(n^{41}\log n)$ |

On the exponential grid, $u$ has order $n^3$, so $d$ has order $n^4 E^3$. The leading convolution setup and repeated scan terms have orders $n^{19}E^{14}$ and $n^{11}E^{17}$ respectively. The schedule adds $P$ to its units. Its accumulator alone contains $\ell(2M^2Q^4)N^2$ of order $nE^{22}$. This dominates both earlier terms and every other summand of the unit formula. Multiplying by $P^2$ gives the corrected projection. The old estimate $n^{13}E^{61}$ omitted the reserve. On the linear path $d$ has order $n^7$, $U,V$ have orders $n^{14},n^{16}$, and the $M^2 n VU$ setup dominates. Here $P$ has order $n^{22}\log n$. In storage $N$ dominates the slot count on the exponential grid, and the slot count dominates $N$ on the linear grid. These are statements about the reserved budgets, with no corresponding lower bound for particular inputs.

## Independence and recovery

* [Gap.recovery](../../Statement/GapRecovery.lean) excludes arbitrary maps of the **whole optimized scalar table** for the exponential success exponent. It leaves joint likelihood information available in W4 untouched. It also explains the absence of an analogous linear obstruction via the $1/M$ success floor.
* [Precision.results](../../Statement/Precision.lean) uses arbitrary real integrands in the observation and normalized density vector, positive additive tolerances and correctness for **every** fixed admissible reply table. On the reveal family each answer is affine in common mass $t$. A strictly interior zero transcript can agree on every finite set with replies for sufficiently small $t>0$. The randomized result uses almost-sure finite dependence there, measurable positive-output events and a common confidence strictly above one half. The exact closed threshold result at an interior $t$ is a separate deterministic statement. Recovery in that declaration uses the reveal family only. The [pairwise scale](../manuscripts/certificates.md) is a separate general input.
* **Oracle distinction for W5.** `Enough read` requires a strict approximation to every real target for each query. A bounded dyadic alphabet for probabilities alone fails that literal condition. To test a proposed robust algorithm for the pilot and CDF accesses without a promise, use the real-valued additive oracle to approximate each genuine probability within half the requested mesh. Clip to $[0,1]$, then round to the nearest mesh point with deterministic ties. The total error is at most one mesh. Set known CDF endpoints exactly. Each interior event or overlap is one allowed function of the normalized densities and each converted answer is fixed independently of the seed. Finite dependence carries through this conversion. This reduction is A27-D, a scope check outside the formal target. W5 does not by itself exclude an oracle promising the **exact floor** of each scaled integral. For example the exact floor of $2^j(1-t)$ distinguishes $t=0$ from every $t>0$ in $[0,1]$, even at fixed $j$. Existence of a particular rounding in `Joint.access` imposes no such privileged convention on the correctness statements.
* [Reliability.obstruction](../../Statement/ExactObstruction.lean) at $n=M=2$ allows any deterministic adaptive $k$ exact scalar probes on $d$ levels. If $4(k+2)<d$, some hidden weights force failure of the finite bracket. There is a $2d$-query recovery specific to this family. A fixed budget independent of the scale differs from charging that scale or using randomness.
* [CostObstruction](../../Statement/CostObstruction.lean) excludes deterministic polynomial scalar probes for [absolute accuracy](../../Statement/AgreementPaths.lean) $1/(4M)$ with shared overlap at least $1/2$ and [relative accuracy](../../Statement/MaskRelativePaths.lean) $1/(128t!)$ with shared overlap at least $1/(1+M)$ for the specified degree-dependent $t$. Both statements concern risk and the order $M+2$ power score for the same output. They apply eventually on either grid for each positive rate, with the hard law allowed to depend on the procedure. The same proof package exhibits a common coarse answer on the absolute hard family. No general failure of the square-root bracket at a shared scale, randomized computation or asymptotic tests follows. None of these query obstructions is a premise needed to justify the positive program.

## Primary comparisons

* [Nipkow, *Verified Root-Balanced Trees*, §4, pp. 3–5](https://www.proof.cit.tum.de/~nipkow/pubs/aplas17.pdf#page=3) distinguishes the value and time projections and explains preserving sharing when extracting the value. This is a precedent for the counter interpretation.
* [Cook and Reckhow, *Time Bounded Random Access Machines*, §4, Theorem 2(a) and proof, pp. 361–362](https://www.cs.utoronto.ca/~sacook/homepage/rams.pdf#page=8) distinguish RAM costs from a sequential simulation. Their theorem is for their specified instruction and recognition model. It does not validate the bit time of this oracle program.
* [Saad et al., *The Fast Loaded Dice Roller*, §4, Algorithm 3, lines 1–5](https://arxiv.org/pdf/2003.03830#page=5) give the dyadic rejection and strict cumulative inversion rule. Capped rejection and searching only a selected interval are additional considerations here.
* [Ziegler, *Real Hypercomputation and Continuity*, Fact 10(a) and discussion preceding §3.3](https://arxiv.org/pdf/cs/0508069#page=8) discusses finite input dependence for name-based computation. The representation matters. W5 has its own randomized quantifiers and proof. I found no corresponding combined result for these experiments in these sources.

## Independent diagnostics

Each block ran separately as `python3 -` under Python 3.14.10, exit 0. All arithmetic is integer or rational with zero rounding error. These diagnostics concern selected cases only.

### Projection

The rows give $n$, bit lengths of $(P,\mathrm{units}-P,\mathrm{work},\mathrm{store})$ at $M=2^n$, the difference of bit lengths for the work formula and the former projection, and the same four bit lengths at $M=n$. These correspond to rates $\log 2$ and $1$.

```python
def cost(n,m):
    w = int.bit_length
    b = w(4*m)+n*n
    K,Q = 2*n*(n+1)*m*(m+1),440*m**3
    J = n*Q
    a = w(Q)+(n+2)*w(m)+b*n
    d = J*a
    h = m*w(d+2)
    s = w(6*n)+h+a
    U,V = (1+d)**2,(1+n*d)**2
    N = (m*m*Q+2*K)*Q**2
    B = 1+n*(s+2+h)+w(J+1)*n*d+w(m)*(n+2)
    H = 2*N*(n+1)
    R = w(K*H)
    tape = H*B*R
    slots = m*m*(3*U+(n+2)*V+1)+4*(n*d+1)+n+1
    setup = slots+2*m*m*n*U*V+4*(n*d+1)+n+s+m+2
    L = w(2*m*m*Q**4)
    P = 4*(m+2)**2*(L*(N+1)+B)+L*(N*(N+1)+N+1)
    P += B+h+s+L+w(J)+w(N)+w(R)+w(slots)+18
    scan = lambda x:x*(w(x)+2)
    draw = scan(m*m)+scan(V)+n*(scan(U)+h)+(2*n+2)*(R+1)
    calls = 2*m*(m-1)*U+N*n*w(d+2)*(m-2)
    it = N*(draw + m*n*(d+m+20) + 100*(m+1)**4*(w(m*Q**2)+1) + 1)
    bulk = setup+calls+it+tape
    W = (bulk+P)*P**2
    S = (slots+n*(h+2)+m+U+V+N+1)*P+tape
    return tuple(map(w,(P,bulk,W,S)))
for n in (16,32,64,128):
    e = cost(n,2**n)
    print(n,e,e[2]-((n**13).bit_length()+61*n),cost(n,n))
```

```text
16 (413, 364, 1239, 616) 210 (148, 169, 463, 242)
32 (766, 647, 2297, 1144) 279 (170, 202, 541, 283)
64 (1471, 1201, 4412, 2201) 429 (192, 235, 618, 324)
128 (2880, 2300, 8639, 4314) 739 (214, 268, 695, 365)
```

### Pilot equality

For the adversarial equality above take $s_0=0$. The columns give $n,M,b$, and numerator and denominator exponent of $r$. In each case an exact floor of the scaled private mass distinguishes this experiment from zero common mass.

```python
from fractions import Fraction as F
for n,m in ((1,2),(4,4),(4,16),(8,8),(8,256)):
    b = (4*m).bit_length()+n*n
    t = F(3,2**b)
    e = t**n * (1-F(1,m))
    assert e>0 and e<F(1,2**(n*n))
    assert t-F(2,2**b)==F(1,2**b)
    assert all(int(2**j*(1-t))<2**j for j in range(b))
    print(n,m,b,e.numerator,e.denominator.bit_length()-1)
```

```text
1 2 5 3 6
4 4 21 243 86
4 16 23 1215 96
8 8 70 45927 563
8 256 75 1673055 608
```

### Rectangular tables and strict interval searches

For this check of the table identities only I used a deliberately short grid outside the accuracy schedule. Cyclic shifts of $(9,5,2,0)/16$ give a uniform mean, with densities equal to the shifted numerators divided by four. I perturbed dyadic input values alternately by one mesh, generating decreases and corrected zero-mass increments. For every ordered pair and every accepted integer threshold I checked that bisection recovers the corrected mass counts. I separately compared the terminal sum with brute force on retained two-letter words in the diagnostic. The algorithm needs only the translated two-dimensional rows. The output gives code count, interval length, multiplicities of (terminal total, total probes in the exhaustive check), and the pooled total.

```python
from itertools import permutations,product
from collections import Counter
M,n,J,d,s = 4,2,2,3,12
base = d+2
C,L = base**M,base**(M-2)
A = (9,5,2,0)
assert sum(A)==16
def digit(x):
    return next((k+1 for k in range(d+1) if
                 x*(J+1)**k>=4*M*J**k),0)
pairs = list(permutations(range(M),2))
def check(i,j):
    order = [k for k in range(M) if k not in (i,j)] + [j,i]
    code = [sum(digit(A[(t-k)%M])*base**r
                for r,k in enumerate(order)) for t in range(M)]
    def response(t):
        x = sum(u<t for u in code)*(2**s//M)
        if t==0 or t==C:
            return x
        return min(2**s,max(0,x+(-1)**(t+i)))
    F = [response(t)+2*t for t in range(C+1)]
    w = [b-a for a,b in zip(F,F[1:])]
    assert min(w)==0 and sum(w)==2**s+2*C
    assert any(response(t)>response(t+1) for t in range(C))
    weights,retained = {},[]
    probes = 0
    for a,b in product(range(d+1),repeat=2):
        l = ((a+1)*base+b+1)*L
        h = l+L
        weights[a,b] = F[h]-F[l]
        seen = Counter()
        for v in range(F[l],F[h]):
            lo,hi = l,h
            depth = 0
            while hi-lo>1:
                mid = (hi+lo)//2
                if F[mid]<=v: lo = mid
                else: hi = mid
                depth += 1
            assert depth<=(L-1).bit_length()
            probes += depth
            seen[lo] += 1
        assert all(seen[t]==w[t] for t in range(l,h))
        retained.extend([t for t in seen])
    row = Counter()
    for a,b in weights:
        for x,y in weights:
            row[a+x,b+y] += weights[a,b]*weights[x,y]
    terminal = sum(v*M**n*J**max(z)*(J+1)**(d*n-max(z))
                   for z,v in row.items())
    def component(t,p):
        k=t//base**p%base-1
        return M*J**k*(J+1)**(d-k)
    full = sum(w[t]*w[u]*min(component(t,p)*component(u,p)
                          for p in (M-2,M-1))
               for t,u in product(retained,repeat=n))
    assert full==terminal
    return terminal,probes
totals = [check(*p) for p in pairs]
print(C,L,sorted(Counter(totals).items()),sum(t for t,_ in totals))
```

```text
625 25 [((1777588224, 3781), 2), ((1783859456, 3776), 2), ((5867034624, 7877), 2), ((5867106560, 7868), 2), ((5868203008, 7877), 2), ((5873305856, 7872), 2)] 54074195456
```

## Verification and verdict

The [verification index](../VERIFICATION.md) supplies exact commands, revisions, repeat information and logs for existing results. Use the [pinned environment](../ENVIRONMENT.md), Lean 4.37.0-rc1 with the pinned Mathlib and Lean4Lean. Successful rows there report the transitive allowance of `propext`, `Classical.choice`, `Quot.sound` and acceptance by both kernels. This was a source audit with no new Lean jobs. The starting verification status is retained here.

| Scope and exact type under `MinimaxTesting` | Revision and first evidence |
| --- | --- |
| [mixtureProof](../../Statement/Formal.lean) | [a0bfb55](../logs/f1-a0bfb55.log) |
| [Gap.recovery](../../Statement/GapRecovery.lean) | [722fa9d](../logs/gap-722fa9d.log) |
| [FourierTests.synthesis](../../Statement/Synthesis.lean) | [01d1a31](../logs/synthesis-01d1a31.log) |
| [Precision.results](../../Statement/Precision.lean) | [2c59026](../logs/precision-2c59026.log) |
| [Experiment.certified](../../Statement/Certified.lean) | [18ee791](../logs/certified-18ee791.log) |
| [rateAndOracle](../../Statement/RateAndOracle.lean) | [f2b5fa1](../logs/rate-oracle-f2b5fa1.log) |
| [streaming](../../Statement/Streaming.lean) | [e6d5475](../logs/streaming-e6d5475.log) |
| [costObstruction](../../Statement/CostObstruction.lean) | [e6d5475](../logs/cost-obstruction-e6d5475.log) |
| [computation](../../Statement/Computation.lean) | [4639118](../logs/computation-4639118.log) |
| [classification](../../Statement/Classification.lean), including [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) | `c81c698`, pending both initial verification and independent repeat. Run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. |

I found no remaining computational requirement in the [brief](../BRIEF.md#computational-usefulness) that demands a different construction, provided the manuscript states the permitted law access, charges all precision inputs, keeps the quiet-cell exception explicit and distinguishes verified schedule bounds from the layout estimates. A blanket uniform finite relative guarantee on additive access alone would be untenable. The brief allows stated precision and separate external integral costs. The deterministic analytical bound covers all experiments. Certification of compiled code, free integration of arbitrary measures, and exact threshold decisions with bounded precision are outside these results. Keep the [board](../BOARD.md#research-avenues) open for the pending verification, manuscripts, repeat checks and independent final review.
