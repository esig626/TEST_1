# V15 · Independent review of screening and simultaneous confidence

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V15_screenverify_01 / V15 |
| Agent and date claimed | screenverify, 2026-12-21 |
| Starting revision | 30808796150d85db3747b544a922429ff70e8d3bfc70649fec8978829ac8b61b |
| Exact question and method | Review screening.md at 3080879 against the original problem, primary sources and the verified declaration scopes. |
| Dependencies and their verification status | W15 at 3080879. Classification passed both kernels at c81c698. Independent repeat tracked in the index. |

## Verdict

**Accepted at `30808796150d85db3747b544a922429ff70e8d3bfc70649fec8978829ac8b61b`.** I found no open objection to [screening.md](../manuscripts/screening.md). This is an independent mathematical and source review. The coordinator handles the clean repeat of [Classification](../VERIFICATION.md) at `c81c698`.

## Claims and attempt history

The coordinator published the assignment at `cdfcda7`. I read the frozen statement, formulation, brief and board, derived the bounds, then checked the [source map](../manuscripts/screening.md#formal-record) against the declarations, logs and references. I used the earlier audits to select additional diagnostics after the derivation. No new theorem or numerical premise is proposed.

| Claim in [W15](W15_screenpaper_01.md) | Label | Reviewed scope at `3080879` |
| --- | --- | --- |
| W15-P | proved | All $n\ge1$, $M\ge2$, all experiments and all allowed readings, including ties, in the two specified modes. |
| W15-D | proved | Every active input, fixed functions of query index, $L\ge1$ and $Q\ge440M^3$ integral. Outside probability $2/K$ the actual completed pair satisfies (3) for the supplied experiment. |
| W15-G | proved | For each fixed compatible array with common $L$, a measurable event of probability at least $1-1/(2L)$ covers every admissible cell. Almost surely all sufficiently late rows work at every $M\ge2$. |
| W15-F | proved | On that event the finite bracket and threshold tests hold in active or promised cells. The numerical sample sets require no designated exception along the path. The all-orders tests apply in every cell. |
| W15-L | proved | On the joint event and almost surely, both grids, every positive rate, both extended exponent pairs and all ordinary limits as specified in Theorem 5. |
| W15-C | proved | Counts for valid inputs on all tapes and polynomial bounds for the stated schedules. External integration costs and the price of a promise remain separate. |

## Independent derivation and attempted disproof

**Target.** The [frozen experiment](../../Statement.lean#L28-L75) uses one pointwise normalized measurable kernel, no prior and product laws. For each $w$, integrating $\sum_iw_ix_i$ gives one. At the dual minimizing $w$, integrating the maximum gives $S$. With $p=M+2$, Hölder and $\|v\|_p^p\le\|v\|_\infty^{p-1}\|v\|_1$ give $S\le1-T\le S^{1-1/p}$, and the finite dimension gives $1-T\le M^{1/p}S\le2S$. Tangency at $S=1$ gives the linear estimate. Since $1-1/p\ge3/4$, the quarter-power tangent gives $1-T\le\sqrt S(1-r/4)$. This reconstructs (1) for the same mean law as in the program. The full common mixture still uses its closed simplex, labelwise orders and both directions with the frozen infinite-divergence conventions.

**Pilot.** Pointwise, the sum of the errors under a distinct pair dominates the smaller product density because the two correct weights sum to at most one. The product of one-letter minima is a lower bound on that smaller density. First-observation maximum likelihood, with any fixed measurable tie rule from the finite list, makes the error at most the largest row sum of overlaps. Thus $a_{ij}^n/2\le r\le(M-1)\max_{i\ne j}a_{ij}$. An active reading forces a true overlap strictly above $\delta$. Under the promise a single pair at $4\delta$ forces activity regardless of the remaining pairs. If all vanish, quiet is compulsory. Unpromised quiet implies $r\le3(M-1)\delta<4M\delta\le2^{-n^2-s_0}$. The strict inequality matters for excluding the inclusive high-error target. At $a_{ij}=3\delta$, readings of $2\delta$ can be quiet. The common blank and private symbols realize these overlaps, with $r=(1-1/M)(3\delta)^n>0$. The decision loses the finite lower bound there. The separate [precision obstruction](../manuscripts/precision.md) uses all admissible replies, positive additive tolerances and almost sure finite dependence at an interior table. An exact flooring oracle can distinguish a private mass below one from one even at unit mesh. W15 draws no conclusion for that stronger input.

**Active estimate.** The one-observation code tests thresholds inclusively in descending order and the CDF uses strict comparison of indices. [Radix](../../Statement/Radix.lean#L18) agrees with the stated top two digit positions and the remaining order. Endpoints are fixed. Diagonal CDF values can use the true law. On distinct pairs the dyadic errors in one difference cost at most two integer units. Adding $2k$ repairs monotonicity even at the worst sign reversal. Clipping preserves a half-mesh error bound and rounding costs at most another half mesh. All replies must be fixed across tapes.

Write $A$ for the integrated sum of unordered minima. Then $2^{-bn}\le A\le M(M-1)r$. The decoded deficit divided by the sum of unordered minima belongs to $[0,1]$, with value zero at zero denominator. Each ordered pair contributes half its minimum times the corresponding corrected word mass, so division by $2W$ in (2) accounts for orientation. The true bin law and repaired law differ by at most $6C2^{-s}$ in the sum of absolute mass differences, by differencing, adding two units and normalizing. Telescoping products, then summing pairs, costs at most $6nCM^{n+2}2^{-s}\le A/Q$. Also $\beta^n\ge1-1/Q$ and $M^{n+2}\beta^d\le M^{n+2}2^{-u}\le A/Q$. The [rounded comparisons](../../Statement/ProposalError.lean) therefore give $A/2\le A'\le2A$ and error at most $10A/Q$ uniformly before optimization. This step allows different perturbations for different pair orders.

The ideal gain event adds at most $6A'/Q$ after normalization, giving $22A/Q$ in total. The correction $44A'/Q$ covers it and leaves loss at most $110A/Q$ after clipping. Now $A\le M^2r$, $r\le2T$ and $Q\ge440M^3$ give all three bounds simultaneously. The integer formula follows by multiplying numerator and denominator by $NQc$ in the corrected expression with $A'=P_0/(2W)$. The denominator is positive on every completion. The [direct predicate](../../Statement/DirectScore.lean#L13) fixes $E$ explicitly. An existential Fourier witness with the same scalar risk and mixture values would be insufficient for this step.

**Actual output law.** At row total $m>0$, summing the geometric probabilities gives an entry of weight $w$ mass $(w/m)(1-(1-m/2^{\lceil\log_2 m\rceil})^R)$, also for $m=1$. The missing mass is at most $2^{-R}$. On an accepted adaptive path multiply those factors using fresh blocks. Each path loses at most $H2^{-R}$ times its ideal mass. This gives total failure including rejection at most $H2^{-R}+2Q^2/N\le2/K$. Conditioning on completion would change some relative probabilities, as the diagnostic below demonstrates.

[Work.deliver](../../Statement/WorkDeliver.lean#L18) identifies the law of the observed gain by all test functions, and the payout identity on the register. [Billed](../../Statement/PathCharge.lean#L61) identifies the charged answer on the same tape. [Delivered](../../Statement/PathDelivery.lean#L50) gives a large set of tapes whose output is an actual pair. [Joint.report_ok and positive_good](../../Statement/JointLaw.lean#L42) transport that set through a bijection on tape indices. Repeated answers retain every preimage. `Joint.Sound` imposes positive-denominator completion even before either accuracy branch is chosen. Projecting `none` to zero first would lose this distinction whenever $r\le2^{-n^2}$. [DecisionClaims](../../Statement/Resolution.lean#L27) sets the exception flag to false for promised inputs and to the low-reading proposition otherwise. Quiet cells have the singleton return $(0,1)$.

**Array and quantifiers.** [JointGrid](../../Statement/JointGrid.lean#L14) chooses measurable uniform index maps from the laws before quantifying over certified inputs. Applying the preceding cell theorem supplies those inputs. In each cell any failure belongs to the inverse image of its exceptional indices. The inclusion need only go one way. The resulting double sum over $n\ge d,M\ge e$ is $1/(Lde)$, by two telescoping sums. Taking $d=1,e=2$ yields the stated confidence. Letting $d$ increase at $e=2$ excludes infinitely many failing rows almost surely. The proof also works under arbitrary dependence with the same marginal bounds by [AllCells.confidence](../../Statement/AllCells.lean#L111). This controls one fixed array. Both real continua of rates are considered after choosing an outcome with eventual uniform row validity.

## Tightness and cost

For either grid, let $m$ denote the actual ceiling and ignore inadmissible indices. Both grids diverge for positive rates. The risk comparison gives $r-y\le(1/(m+2)+1/(4m))r$ on the full branch, and $r-y\le2^{-n^2}$ otherwise. This recovers intermediate limits and nonconvergence without assuming monotonicity or a common observation space. The growth of $m$ matters. For constant $m=2$ and identical laws the ideal score $1-2^{-3/4}$ is strictly below $r=1/2$.

| Test | Full mixture $B$ | Returned $y$ on the stated events |
| --- | --- | --- |
| Finite | $1-\sqrt S\le B\le r$. | Active and promised cells have $1-\sqrt{1-B}\le y\le1-(1-B)^2$ and $1-\sqrt S\le y\le r$, since $r/(4M)\le r\sqrt S/4$. The positive quiet example fails the lower comparison. |
| Error exponent | Both liminf and limsup agree with risk on exponential and linear grids by $r/2\le B\le r$. | Same on both grids. Full comparisons preserve zeros and cost at most $\log(2)/n$ on positive terms. Quiet exceptions cost nothing eventually at any fixed finite cutoff since both exponents are at least $n\log 2$. All cuts determine both extended limits. |
| Success exponent | Linear liminf and limsup are zero by $S\ge1/m$. On the exponential grid [the matched arrays](../../Statement/GapRecovery.lean#L84) allow $\gamma/2$ instead of $\gamma$. | Both limits match true success on the exponential grid and vanish on the linear grid. Full cells have $S\le1-y\le2S+r/(4M)\le9S/4$. The quiet exception has $1-y=1\le2S$. |
| Rates for either endpoint | Both sets match risk separately on each grid, including all boundary memberships. | Both sets match separately on each grid. Every real limit agrees with risk. The event covers even noninterval and empty sets. |

In the numerical tests $c_M\ge5/8$. The sufficient and necessary cutoff differences are $(1-c_M)\varepsilon$ and $\min((1-c_M)(1-\varepsilon),5\varepsilon/4)$. The [sample sets](../../Statement/AllCellsTests.lean#L58) give inclusions on any path with no designated exception. Requiring every later admissible index preserves inclusion, even for empty sets. An unpromised quiet index uses Theorem 1 separately. For equality in either direction, $T_k$ lies between $\alpha_k r$ and $r$ and $\alpha_k\to1$. Taking limits gives both converses in the all-orders memberships. These are analytical tests with no finite stopping guarantee.

For $m=M,\lceil e^{n\gamma}\rceil,\lceil n\gamma\rceil$ substitute the indicated $m$ in [§7](../manuscripts/screening.md#7-precision-and-cost-per-cell). The transform has one parameterized one-letter integral, two dimension-$m$ Euclidean integrals, $m$ weights with $m+1$ constraints and two scalar parameters. The numerical method scans at most $m(m-1)$ pilot queries at $b$ fractional bits. An active run adds at most $2m(m-1)(d+1)^2+Nn(m-2)\ell(d+2)$ CDF calls at $s$ bits and reserves $HBR$ random bits. The second summand vanishes at $m=2$. This counts an indexed computation, without materializing the exponential CDF or every tape. I checked `slots`, `store`, `units` including the width reserve, and the factors of two in the charged work and units against [ResourceSchedule](../../Statement/ResourceSchedule.lean#L13) and [PathCharge](../../Statement/PathCharge.lean#L61). Put $j=s_0$ without a promise and $j=b_0+2$ with one. The [budget bound](../../Statement/ResourceBounds.lean#L95) at $(n,m,j,L,q)$ is $(n+m+j+L+q+2)^k$ for one $k$. It includes the selected active budget, storage and a pilot reserve. At fixed auxiliary inputs the exponential grid allows exponential growth in $n$ and the linear grid polynomial growth. These are arithmetic and indexed storage schedules. They exclude the integration cost, obtaining $b_0$, compiler costs and construction of an infinite array.

## Primary references

I opened the cited papers and checked the specific locations.

* [Saad, Freer, Rinard and Mansinghka, §4, Algorithm 3](https://arxiv.org/pdf/2003.03830#page=5) uses dyadic rejection and strict cumulative inversion with uncapped trials. The finite cap, missing mass and adaptive composition in W15 are additional arguments.
* [Vákár and Ong, §10, Lemmas 5–6](https://arxiv.org/pdf/1810.01837v2#page=29) describe uniform randomization into standard Borel targets and the subprobability version with a failure outcome. Here finite index sets suffice. The unknown sampling laws do not need such a realization.
* [Howard, Ramdas, McAuliffe and Sekhon, Appendix A.1, equation (46) and following paragraph](https://arxiv.org/pdf/1810.08240v10#page=26) use summable allowances and restriction to a tail. The rectangular allocation here follows by elementary subadditivity. None of these citations is offered as a prior proof of the complete screening theorem.

## Independent exact diagnostics

The manuscript uses no numerical premise. Each block below ran as `python3 -` with Python 3.14.10 and exited 0. All checks use integer or rational arithmetic. Reported floors are exact.

### Binary pool and costs

I reconstructed [A23](A23_screenaudit_01.md) and [A24](A24_chargeaudit_01.md) at $n=L=1,M=2,Q=3520,b=5$ with blank probability $1/8$ and exact CDF replies. For the sum of the correction masses group exponent pairs by maximum $i$ with multiplicity $2i+1$. The matrix recurrence uses $v_0=(0,1,1)$ and successive coordinates $(S_i,(2i+1)J^i,J^i)$, where $S_{i+1}=(J+1)S_i+(2i+1)J^i$. Thus $P_0=8S_{d+1}+2^{s-1}J^i(J+1)^{d-i}$ when $i$ is the first common exponent. The pool lies strictly between consecutive powers of two, so all ones can reject. The tape with all zero bits keeps weights symmetric and has a common tick computed by two integer square roots. Fourth powers show $0.050<T=(1-2^{-3/4})/8<0.051$. Its payout lies in $[49065,49066)/10^6$. The rejected zero would meet the weaker screening criterion at $r=1/16$.

The first four lines check the [A27](A27_coverage_01.md) bit lengths of $P,\mathrm{units}-P,\mathrm{work},\mathrm{store}$ on $m=2^n$ and $m=n$. Next come $(b,K,Q,d,s,N,H,B,R,HBR)$ for the [A18](A18_order_01.md) schedule at $b=0$ and the binary example, then common exponent, pool width, residue, tick, floored millionths, calls, $P$ and units. The next lines check setup, update and first rejection, last rejection and all-zero completion costs. The final lines give the three-label schedule, interval width, preparation calls and extreme probe depths.

```python
from fractions import Fraction as F
from math import isqrt
w = int.bit_length

def budget(n,m,b):
    Q = 440*m**3
    K = 2*n*(n+1)*m*(m+1)
    J = n*Q
    u = w(Q)+(n+2)*w(m)+n*b
    d = J*u
    h = m*w(d+2)
    s = u+w(6*n)+h
    B = 1+n*(s+2+h+d*w(J+1))+(n+2)*w(m)
    N = m*m*Q**3+2*K*Q**2
    H = (2*n+2)*N
    R = w(K*H)
    assert F(2*Q**2,N)+F(H,1<<R) <= F(2,K)
    tape = B*R*H
    U,V = (d+1)**2,(n*d+1)**2
    calls = 2*m*(m-1)*U+N*n*(m-2)*w(d+2)
    slots = m*m*(3*U+(n+2)*V+1)+4*(n*d+1)+n+1
    g = w(2*m*m*Q**4)
    P = 18+B+h+s+g+sum(map(w,(J,N,R,slots)))
    P += 4*(m+2)**2*(g*(N+1)+B)+g*(N+1)**2
    scan = lambda j: j*(2+w(j))
    draw = scan(m*m)+scan(V)+n*(scan(U)+h)+(2*n+2)*(R+1)
    stage = draw+m*n*(d+m+20)+100*(m+1)**4*(w(m*Q**2)+1)+1
    setup = slots+2*m*m*n*U*V+4*n*d+n+s+m+6
    units = P+setup+calls+tape+N*stage
    store = (slots+n*(h+2)+m+U+V+N+1)*P+tape
    if n > 1:
        return tuple(map(w,(P,units-P,units*P**2,store)))
    print(b,K,Q,d,s,N,H,B,R,tape)
    return J,d,s,U,N,R,B,tape,calls,P,units

for n in (16,32,64,128):
    print(n,[budget(n,m,n*n+w(4*m)) for m in (2**n,n)])
budget(1,2,0)
J,d,s,U,N,R,B,tape,calls,P,units = budget(1,2,5)
def mm(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
A = [[J+1,1,0],[0,J,2*J],[0,0,J]]
v = [[0],[1],[1]]
for bit in reversed(bin(d+1)[2:]):
    if bit == '1':
        v = mm(A,v)
    A = mm(A,A)
i = 1
while (J+1)**i < 2*J**i:
    i += 1
pool = 8*v[0][0] + (1<<(s-1))*J**i*(J+1)**(d-i)
width = w(pool-1)
assert width <= B and (1<<(width-1)) < pool < 1<<width
assert w(2+(1<<(s-3))-1) <= B
tick = J-isqrt(isqrt((J**4-1)//8))-1
assert 8*(J-tick)**4 >= J**4 > 8*(J-tick-1)**4
W = ((1<<s)+2*(d+2)**2)*(J+1)**d
num,den = pool*(tick-44), 2*J*W
assert 0 < 49065*den <= num*10**6 < 49066*den
assert 8*600**4 > 1000**4 > 8*592**4
assert F(51,1000)-F(49065,10**6)<F(1,128)
print(i,width,pool%16,tick,num*10**6//den)
print(calls,P,units)
def scan(U,i):
    def mids(a,b):
        if b == a+1: return 0
        t = (a+b)//2
        return t+(mids(a,t) if i<t else mids(t,b))
    return 2*U+mids(0,U)+2
assert scan(U,0) == 3*U+2-U.bit_count()
a = 2*U*(2*U+9)+4*d+7
base = a+2+tape+(d+s+8)
trial = 2*6+2*10+4*3+3*4-1+20
tickcost = 5+w(2*J*J)*(trial+2)
gaincost = 32+4*(3*tickcost+6)
one = scan(4,1)+2*scan(U,0)+2+1+(2*d+43)+gaincost
first = base+R+10
last = base+(N-1)*one+scan(4,1)+2*scan(U,i*(d+2))+R+2
paid = base+N*one+9
assert first < paid < last <= 2*units
print(a,d+s+8,2*d+43,gaincost,one)
print(first,last,paid)
j,d,s,u,N,R,*_ = budget(1,3,5)
length = d+2
print(length,12*u,(w(length)-1,w(length-1)))
```

```text
16 [(413, 364, 1239, 616), (148, 169, 463, 242)]
32 [(766, 647, 2297, 1144), (170, 202, 541, 283)]
64 [(1471, 1201, 4412, 2201), (192, 235, 618, 324)]
128 [(2880, 2300, 8639, 4314), (214, 268, 695, 365)]
0 24 3520 63360 53 175051571200 700206284800 760414 44 23427653121395916800
5 24 3520 80960 60 175051571200 700206284800 971623 44 29934807366474137600
2441 953911 8 1426 49065
26218734084 1562795682148245793258267 1643487928658216116294542
171855504359860456989 81028 161963 23216 39328286303
201790311726334675673 7086268621680248571435 7086268621669923949228
5 48 11880 297000 85 15103638950400 60414555801600 4158151 52 13063067972290899763200
297002 1058515128012 (18, 19)
```

### Pilot ties, simultaneous events and rejection

The five quiet examples give $n,m,b$ and numerator and denominator exponent of risk. The next two lines count quiet, positive ties, active, promised inputs and ties at true overlap $3\delta$, grouping errors by their maximum. The following counts check the A18 pilot cases, then corrected masses with a plateau. For A23 and A24 I computed the widths of bad intervals on a common dyadic space. Aligning starts gives union equal to the maximum, concatenating the intervals gives their sum. I checked all finite tail rectangles. The last example isolates the effect of conditioning on completion in a two-call toy recursion with one attempt per call. With identical ideal branch probabilities, the first branch has conditional mass $4/7$.

```python
from fractions import Fraction as F
from itertools import product
for n,m in ((1,2),(4,4),(4,16),(8,8),(8,256)):
    b = (4*m).bit_length()+n*n
    r = F((m-1)*3**n,m<< (b*n))
    assert 0 < r < F(1,1<<(n*n))
    print(n,m,b,r.numerator,r.denominator.bit_length()-1)
for k,reps in ((4,192),(8,1)):
    ct = [0]*5
    for x,e in product(range(6*k+1),range(-k,k+1)):
        # Multiplicity of the maximum of two signed reply errors.
        mult = reps*(2*(e+k)+1)
        lo = x+e <= 2*k
        assert (x <= 3*k if lo else x > k)
        promised = x==0 or x>=4*k
        assert not promised or lo == (x==0)
        for a,ok in enumerate((lo,0<x and x+e==2*k,not lo,promised,x==3*k and lo)):
            ct[a] += mult*ok
    print(*ct)
quiet = active = hidden = 0
for n,m,s in product(range(1,9),(2,3,7,32),(0,1,7)):
    b = (4*m).bit_length()+n*n+s
    for a,h in product((0,1,2,3,4,1<<b),(-1,0,1)):
        if a+h <= 2:
            assert F((m-1)*a,1<<b) < F(1,1<<(n*n+s))
            quiet += 1
            hidden += (a>0)
        else:
            active += 1
            assert a > 1
print(quiet,active,hidden)
cdf = [0,5,3,4,8]
print([y-x+2 for x,y in zip(cdf,cdf[1:])])

for N,M,L,u,p,z in ((5,8,3,10,5,1),(7,9,2,12,4,2)):
    D = 1<<(u+p-1)
    widths = {}
    for n,m in product(range(1,N+1),range(2,M+1)):
        t = 1<<(u+(n+z*m)%p)
        w = (D//t)*(t//(L*n*(n+1)*m*(m+1)))
        assert F(w,D)<=F(1,L*n*(n+1)*m*(m+1))
        widths[n,m]=w
    for d,e in widths:
        A = [w for (n,m),w in widths.items() if n>=d and m>=e]
        assert F(max(A),D)<=F(sum(A),D)<=(
            (F(1,d)-F(1,N+1))*(F(1,e)-F(1,M+1))/L)
    print(F(max(widths.values()),D),F(sum(widths.values()),D))

# Two adaptive calls, padded blocks. Children of row (1,1) use
# totals 1 and 3. One trial per row. First branch exits deterministically.
from collections import Counter
f = Counter()
for x,y in product(range(4),repeat=2):
    f[(0,1) if not x%2 else ((1,2) if y<3 else None)] += 1
assert f == {(0,1):8,(1,2):6,None:2}
print(f,F(8,14))
```

```text
1 2 5 3 6
4 4 21 243 86
4 16 23 1215 96
8 8 70 45927 563
8 256 75 1673055 608
116928 15552 271872 155520 192
4097 289 10064 5202 1
864 864 576
[7, 0, 3, 6]
227/8192 1639/16384
341/8192 5643/32768
Counter({(0, 1): 8, (1, 2): 6, None: 2}) 4/7
```

### Transfer inequalities and short-grid table

I independently tested the A18 direct constants at 384 perturbations on the blank family and 100 finite order checks with a later order reversing each decision. These perturbations test the inequalities alone. The A27 short-grid check compares exact terminal totals and probe counts by weighting each search-tree leaf by its corrected mass. It uses the cyclic example with $(M,n,J,d,s)=(4,2,2,3,12)$ outside the accuracy schedule. The final count checks the A18 optional padded prefix identity with integer atom weights. No conclusion on estimator accuracy follows from the short grid.

```python
from fractions import Fraction as F
from itertools import product,permutations
from collections import Counter
count=0
for m,k,n,t in product((2,3,5,9),(1,4),(1,3),(F(1,8),F(1))):
    q, u = 440*k*m**3,t**n
    A,r = u*(m*(m-1)//2),u*F(m-1,m)
    def le_T(x):
        a = m*(1-x/u)
        return a>=0 and a**(m+2)>=m
    for p,h,z in product((A/2,A,2*A),(-10,10),(-6,2)):
        loss = ((44-z)*p-h*A)/q
        assert 0<=loss<=min(110*A/q,110*m*m*r/q,r/(4*m))
        assert le_T(loss) and le_T(loss*q/(220*m*m))
        count+=1
print(count)
count=0
for h in (2,5,11,23,64):
    for p in [*range(2,h+1),16*h]:
        a,b = F(1,2)-F(1,8*h),F(1,4)+F(1,32*h)
        assert ((2-2*a)**p < 2)==(p<=h)
        assert ((2-4*F(p-1,p)*b)**p > 2)==(p<=h)
        count+=p<=h
print(count)

def totals(i,j):
    order = [i,j]+[k for k in reversed(range(4)) if k!=i and k!=j]
    keys=[]
    for x in range(4):
        y=0
        for k in order:
            r=(9,5,2,0)[(x-k)%4]
            digit=next((a+1 for a in range(4) if 16*2**a <= r*3**a),0)
            y=5*y+digit
        keys.append(y)
    cdf = [0]
    for t in range(1,625):
        approx=1024*sum(v<t for v in keys)+(-1)**(t+i)
        cdf.append(min(4096,max(0,approx))+2*t)
    cdf.append(4096+1250)
    mass = [b-a for a,b in zip(cdf,cdf[1:])]
    assert min(mass)==0
    def depth(a,b,r):
        if b==a+1: return r*mass[a]
        t=(a+b)//2
        return depth(a,t,r+1)+depth(t,b,r+1)
    probes=0
    bins=[]
    for a,b in product(range(4),repeat=2):
        start=(5*a+b+6)*25
        bins.append((a,b,sum(mass[start:start+25])))
        probes+=depth(start,start+25,0)
    total=0
    for (a,b,u),(c,d,v) in product(bins,repeat=2):
        t=max(a+c,b+d)
        total+=u*v*16*2**t*3**(6-t)
    return total,probes
pairs=Counter(totals(*p) for p in permutations(range(4),2))
print(sorted(pairs.items()),sum(x*k for (x,_),k in pairs.items()))
cnt=0
for i,j in permutations(range(4),2):
    order=[i,j]+[a for a in range(4) if a not in (i,j)]
    rank=lambda x:sum(x[a]*3**(3-h) for h,a in enumerate(order))
    old=sorted(rank((a,b,0,0)) for a,b in product(range(3),repeat=2))
    priv=[rank(x) for x in ((0,0,1,0),(0,0,0,1))]
    v=[0]*81
    for t,k in enumerate(old): v[k]=2*(t+1)
    for k in priv: v[k]=45
    for t in range(82):
        g=sum(x<t for x in old)
        assert sum(v[:t])==g*(g+1)+45*sum(x<t for x in priv)
        cnt+=1
print(cnt)
```

```text
384
100
[((1777588224, 3781), 2), ((1783859456, 3776), 2), ((5867034624, 7877), 2), ((5867106560, 7868), 2), ((5868203008, 7877), 2), ((5873305856, 7872), 2)] 54074195456
984
```

## Formal verification evidence

I checked each archived first-pass log below, the available independent repeat logs and the compressed output digests where applicable. Each listed pass reports frozen checks, Lean 4.37.0-rc1 on Linux AArch64, the transitive axiom list `propext`, `Classical.choice` and `Quot.sound`, acceptance by Lean and Lean4Lean, and exit 0. The [pinned environment](../ENVIRONMENT.md) supplies Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The local Lean sources and verifier have no changes from `c81c698eaee5d2941acabf8dfbf2e80e3dec0e4b0e632a7cc30af03a31f07127` to `3080879`. The historical first runs are cited at their own revisions. I reviewed the declarations and archived evidence without running Lean.

Prepend `bash scripts/verify.sh` to the arguments in each row. The links give the theorem types. [W15](W15_screenpaper_01.md#formal-verification) gives full source hashes.

| Type and scope | Command arguments | First log and declarations | Independent repeat |
| --- | --- | --- | --- |
| [Classification](../../Statement/Classification.lean#L28) and [Resolution](../../Statement/Resolution.lean#L15), W15-P/D/G/F/L/C | `theorem Statement.Classification MinimaxTesting.classification` | [c81c698](../logs/classification-c81c698.log), 55,477 | [Coordinator's index](../VERIFICATION.md) |
| [Frozen theorem](../../Statement/Formal.lean#L13), W15-F/L | `f1 Statement.Formal MinimaxTesting.mixtureProof` | [a0bfb55](../logs/f1-a0bfb55.log), 34,981 | [9b2858b](../logs/clean-f1-9b2858b.log) |
| [Scalar gap](../../Statement/GapRecovery.lean#L84), W15-L | `theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` | [722fa9d](../logs/gap-722fa9d.log), 34,401 | [722fa9d](../logs/clean-gap-722fa9d.log) |
| [Analytical comparison](../../Statement/Synthesis.lean#L17), W15-D/F/L | `theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis` | [01d1a31](../logs/synthesis-01d1a31.log), 53,521 | [01d1a31](../logs/clean-synthesis-01d1a31.log) |
| [Real additive oracle](../../Statement/Precision.lean#L544), W15-P | `theorem Statement.Precision MinimaxTesting.Precision.results` | [2c59026](../logs/precision-2c59026.log), 28,011 | [2c59026](../logs/clean-precision-2c59026.log) |
| [Overlap inequalities](../../Statement/Certified.lean#L13), W15-P/D | `theorem Statement.Certified MinimaxTesting.Experiment.certified` | [18ee791](../logs/certified-18ee791.log), 53,564 | [119f6cb](../logs/clean-certified-119f6cb.log) |
| [Optimizer and grid](../../Statement/Streaming.lean#L15), W15-D | `theorem Statement.Streaming MinimaxTesting.streaming` | [e6d5475](../logs/streaming-e6d5475.log), 53,559 | [e6d5475](../logs/clean-streaming-e6d5475.log) |
| [Rounding, tapes and concentration](../../Statement/Computation.lean#L87), W15-D/G/F | `theorem Statement.Computation MinimaxTesting.computation` | [4639118](../logs/computation-4639118.log), 54,626 | [4639118](../logs/clean-computation-4639118.log) |

## Outcome

**V15 accepts W15 at `3080879` without a requested change.** The finite guarantee for unpromised positive quiet cells fails explicitly. The simultaneous confidence and asymptotic statements survive that exception for the fixed array. W15 does not supply an unconditional finite numerical approximation with polynomial precision on arbitrary laws. The [board](../BOARD.md#research-avenues) tracks the related papers and completion decision. At review time the independent clean repeat of Classification remained with the coordinator.
