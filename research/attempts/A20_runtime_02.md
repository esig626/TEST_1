# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A20_runtime_02 / A20 |
| Agent and date claimed | runtime, 2026-12-21 |
| Starting revision | f4c85b9ef4d52c609a434432de74c34864cd6e3e10e0aca0b0ca3d125b94bae6 |
| Exact question and method | Extend A19 to the T34 reachable-state invariants, arithmetic and operation counts, including all completed prefixes before rejection. |
| Dependencies and their verification status | [T34](T34_register_01.md), from RegisterBounds at `f4c85b9` through Registers at `764983a`. Joint verification pending. |
## Claims and disposition

The coordinator published A20 at `4356472`. The following mathematical claims remain **sketch** pending the project's verification procedure.

| Claim | Quantifiers and result | Outcome |
| --- | --- | --- |
| A20-S | For $M,Q>0$, any `Safe` register after $t$ updates and every vector in $\mathbb N^M$, one update preserves `Safe` at $t+1$. | Independent check passed. No statistical premise. |
| A20-C | The specified eager arithmetic schedule agrees with `Work.advance`. It costs the polynomial in $M$ and the tick length below for $M,Q>0$. | Independent count passed. Exact for the instrumented schedule. |
| A20-P | For $M,Q>0$ every finite sequence of calls, started from a safe register, agrees with `Work.loop`, keeps the last safe state and charges one advance per completed draw. | Includes all prefixes before rejection and the first failed call's reported probes. |
| A20-W | At bounded vector entries, the threshold and register operations have polynomial bit widths as specified below. | Depends on a bound for the input digits, supplied by [T33](T33_coord_20.md) in the estimator. |
| A20-D | For $M,Q>0$ and every $t$-update prefix from the specified initialization, $v_t\ge M^t G^{t^2}$. | Additional paper sketch for unreduced register storage. |

## Independent derivation and challenge

### A20-S. Propagating safety

Write $a_i$ for the stored weights, $d=\sum_i a_i$, $u/v$ for the accumulator, $G=MQ^2$ and $K_0=2G^2$. The inductive bounds in [`Safe`](../../Statement/RegisterBounds.lean#L16) are

$$0<d\le M K_0^t,\qquad 0<v\le K_0^{t(t+1)/2},\qquad 0\le u\le t M Q v.$$

The initialization satisfies these, including the unit denominator. For an arbitrary nonnegative integer vector $b$, [T17](T17_gain_01.md) permits taking the true vector to be $b$ itself with common denominator one. The smoothed weight is at least $1/(MQ)$ at every coordinate. Nonnegative raw gains have smoothed weighted sum at most one, so the accepted integer tick $k_i$ is at most $G$. This also handles zero pair mass, where every tick is zero. Therefore

$$c_i=M(Q-1)k_i+\sum_j k_j\le M Q G,\qquad
s=\sum_i a_i c_i\le M Q D,\qquad D=dG.$$

After one advance, $a_i'=a_i(G^2+c_i)$ gives $0<d'\le dK_0$ since $M Q\le G$. Also $D\le M^2Q^2 K_0^t\le K_0^{t+1}$. Now $v'=vD$ and $u'=uD+vs$ imply both $v'\le K_0^{(t+1)(t+2)/2}$ and $u'\le (t+1)M Qv'$. The argument uses only the safety inequalities and arbitrary $b$. Zeros among the $a_i$ are allowed, even though the particular initial state has all entries positive.

### A20-C. Recounting operations

I expanded the schedule independently, treating every natural product, sum, truncated subtraction, minimum, comparison, Boolean conjunction, trial output selection, digit shift and integer logarithm as one primitive. A power $x^j$ uses $j$ multiplications starting from one, and a sum charges one addition per term starting from zero. The schedule evaluates both sides even on a failed sign check or zero mass. It excludes indexing, storage, loop control and collecting the instrumentation itself. In particular `seek` uses a branch to choose the next lower endpoint. Only a shift and an addition are charged for forming each trial index.

Put $p=M+2$, $h=1+\lfloor\log_2 G\rfloor$. The ordered pair sum takes $2M(M-1)+M$ operations, including a final addition for each row. Each coordinate $X_i=(M(Q-1)a_i+d)b_i$ costs five. Recomputing both masses, the power sum over $M$ coordinates and both comparison products gives a per-trial count

$$T=2(2M(M-1)+M)+M(p+6)+p(p-1)+2p+(p-1)+20=6M^2+12M+27.$$

The constant 20 consists of three exponent operations, three operations for $A=2Qb_i$ and $B=k\,\mathrm{mass}(b)$ beyond the mass itself, five for recomputing $X_i$, two products, the guarded subtraction, two comparisons and a conjunction, and two zero tests plus selection. One tick costs $H=h(T+2)+5$, counting the three multiplications for $G$, integer log and increment. One $c_i$ costs $(M+1)H+M+4$ because its own tick and the whole sum are computed separately. The weight vector and the reward scan each evaluate all $M$ numerators. The extra work is $M+4$ for $d,D$, $9M$ for the updates, $2M$ for the reward scan, and four for the fraction. Hence the exact count simplifies to

$$C=h(12M^4+36M^3+82M^2+58M)+12M^2+30M+8
\le100(M+1)^4(h+1).$$

The inequality follows coefficient by coefficient. An alternative convention charging the search-state branch as a selection would add $2M(M+1)h$. I raised the distinction with the author and coordinator. I found no mismatch under the stated convention. In particular a counted eager schedule is allowed to spend extra operations on rejected trials. A faster shared schedule from [T17-C](T17_gain_01.md) must be costed separately.

### A20-P. Which prefixes are covered

In [`Register.run`](../../Statement/RegisterLoop.lean#L18), let $c$ be the number of successful draws before the first rejection, truncated at $N$. The first $c$ updates have cost $cC$. The sum of reported probes contains precisely the first $\min(N,c+1)$ calls. A failed draw contributes its reported probe count and leaves the register intact. A successful draw adds one update and invokes the induction on the suffix with the updated state, so the final retained register is safe at $t+c$. For $N=0$ this is the input state. Success occurs exactly when $c=N$. Applying the theorem to every restriction of a given tape to its initial $m\le N$ positions checks intermediate prefixes, including those which have already stopped. There is no assumption of independence here.

The generic result preserves the supplied probe field. An arbitrary call can report zero irrespective of its actual work. To obtain an oracle count one must instantiate it with [T33's `raw`](../../Statement/WorkPool.lean#L16) and the table assumptions from [A19](A19_runtime_01.md). The standalone bound on optimizer operations excludes the call, vector decoding and output correction. Instantiating `loop_positive` on a returned register gives $v>0$. Together with T33's $W,N,Q>0$, this excludes a zero payout denominator on every successful estimator tape.

### A20-W. Widths and attempts at overflow

Assume $V\ge\max(2,M,Q,d,\max_j b_j)$. A tick at a trial can exceed the accepted cap, but $k<2^h\le2G\le V^4$. Every ordered pair subtotal is at most $M^2 V\le V^3$. Therefore $A\le V^3$ and $B\le V^7$. Also $M(Q-1)a_i+d\le M Q d\le V^3$, $X_i\le V^4$ and $S=\sum_i X_i^p\le V^{4p+1}$. With natural subtraction, $0\le A-B\le A$ even when the sign check fails. Partial powers are bounded separately. In particular $S^{p-1}\le V^{(4p+1)(p-1)}$ holds even at $A-B=0$, where using only the full product as a bound would fail. Left and right products use exponents at most $4p^2-p$ and $4p^2-1$. Both are at most $V^{4p^2}$ in value, as are the factors at all intermediate exponents, including the initial one. Nonnegative accumulation controls all prefix sums and both contributions to $u'$.

If $K_0\le 2^L$, write $b_t=t(t+1)/2$ and $\omega_t=L(b_t+t+1)+1$. Since $t\le K_0^t$ and $M Q\le K_0$, each of $v,tv,u$ is at most $K_0^{b_t+t+1}<2^{\omega_t}$. Both $d$ and $D$ are at most $2^{L(t+1)}$, including the upper endpoint. For any subset of indices the partial tick sum is at most $M G\le M^2 Q^3$, the partial reward numerator is at most $M Q D\le2^{L(t+2)}$ and the updated weight subtotal is at most $2^{L(t+2)}$. Nonnegative accumulator terms $uD$ and $vs$ are each strictly below $2^{\omega_{t+1}}$, just like $vD$. This checks the separate strict and inclusive width conventions.

The safety conclusion alone does not bound trial bit work. For fixed $M=2$, $Q=1$ and initial register, arbitrary $b=(2^j,0)$ has zero pair mass, while the eager calculation of $A$ already uses $j+2$ bits. Let $d_g$ denote the grid depth, distinct from $d$ above. For the actual proposal use $b_i\le M^n(J+1)^{n d_g}$, since every component is at most $M(J+1)^{d_g}$ even when $J=0$. Take any nonnegative integers $L,A_g,B_g$ with $K_0\le 2^L$, $J+1\le 2^{A_g}$ and $M\le 2^{B_g}$. Then [`uniform`](../../Statement/Registers.lean#L12) takes

$$H=\max(LN,A_g n d_g+B_g n),\qquad V=2^H.$$

For each advance at $t<N$, $t+1\le N$ gives $V\ge2^{L(t+1)}\ge\max(K_0,d)$. The other argument to the maximum bounds all $b_i$ on the same exponential scale. Hence $V^{4p^2}=2^{4Hp^2}$ suffices throughout the search. The inclusive endpoint takes $4Hp^2+1$ bits. With $N=0$ there is no advance and the theorem never needs $V\ge2$. Taking the least admissible $L$, all integer operands in advances have

$$P=O\left(1+p^2\log_2 V+(N+1)^2\log_2 K_0\right)$$

bits. The aggregate budget at schoolbook precision is $O(N C P^2)$ bit work and $O(M P)$ working bits for the advances with iterative loops and materialized vectors. This estimate assumes a fixed number of accumulators per coordinate. It excludes the tape and the table storage, which [A19-C](A19_runtime_01.md) counts separately.

### A20-D. A lower bound on the unreduced denominator

Start with all weights one, $v_0=1$. On every path with $t$ completed updates, each weight grows by a factor at least $G^2$ at each update because $c_i\ge0$. Thus $d_j\ge M G^{2j}$ and $D_j\ge M G^{2j+1}$. Multiplying these lower bounds gives

$$v_t=\prod_{j=0}^{t-1}D_j\ge M^t G^{t^2}.$$

This is attained for zero vectors in the unrestricted register path. Together with A20-S, for $M\ge2$ and $t\ge1$ it gives $\Theta(t^2\log_2 G)$ bits in an explicit binary representation of this denominator alone. The lower bound concerns this particular state, including on successful prefixes of actual estimator runs. It leaves fraction reduction, implicit storage, different recurrences and alternative estimators open. This additional observation has no corresponding declaration in the replay target.

## Tightness and scaling

At $M,Q>0$ the instrumented evaluator returns exactly the same option value, with the same probe count, as the uninstrumented loop on every tape. Hence it preserves the [A19 comparison](A19_runtime_01.md#scope-against-the-four-tests) verbatim on the corresponding probability event. This includes the finite guarantee for every eligible experiment, both exponent liminf and limsup on each grid including zeros, and both endpoint rate sets with all boundaries given eventual good comparisons. The full mixture itself can lose success exponent on the exponential grid by [I3](I3_formal_02.md). Both success exponents vanish on the linear grid. This analysis gives no sample-membership decision or impossibility claim.

With $E=\lceil e^{n\gamma}\rceil$ and $F=\lceil n\gamma\rceil$ for fixed $\gamma>0$, substitute the indicated label count in every dependent parameter from A19. Restrict to $F\ge2$. The register adds no new parameters, constraints or integrals.

| Resource | General | Exponential | Linear |
| --- | --- | --- | --- |
| Primitive advance operations | $\le NC$ | $\le N_E C_E$ | $\le N_F C_F$ |
| Bit work on registers | $O(N C P^2)$ | $O(N_E C_E P_E^2)$ | $O(N_F C_F P_F^2)$ |
| Register memory | $O(MP)$ | $O(E P_E)$ | $O(F P_F)$ |

The register schedule grows with the numerical horizon. For the original $Q=440M^3$ and $N=M^2Q^3+2KQ^2$ the primitive bound is $O((M^{15}+KM^{10})\log(2M))$. For polynomial confidence parameter $K$ in $n,M$, it is exponential in $n$ along the first grid and polynomial along the second. Bit work additionally depends on the precision of the decoded vectors.

## Literature comparison

* [Cesa-Bianchi, Mansour and Stoltz, Lemma 2 and equations (6)–(7)](https://arxiv.org/pdf/math/0602629#page=9) give the product update's reward analysis. Clearing the rational factors multiplies all coordinates by the same positive constant. The integer state bounds here follow from the specific tick cap.
* [Niu, Sterling, Grodin and Harper, Figure 4, section 3.1, Step and Bind rules](https://arxiv.org/pdf/2107.04663v2#page=15) describe adding charges during sequential composition. T34 checks its own finite counters and value equality in Lean. I make no novelty claim for the cost technique or for the resulting polynomial.

## Attempt history and formal scope

On 2026-12-21 I reviewed `RegisterBounds` at `f4c85b9`, `RegisterCost` at `438d4b0`, `RegisterLoop` at `7402e7c`, `RegisterTrials` at `0420859`, `RegisterSpace` at `1f24cdb` and `Registers` at `764983a`. I tried zero denominators, zero pair mass, overshooting the tick cap, a zero final product masking a large intermediate factor, and rejection before and after updates. Positive denominators are invariant. Zero and overshoot branches are handled by the stated semantics. The width proof must retain the input bound even though the safety and operation-count arguments allow unbounded natural vectors.

Use `bash scripts/verify.sh theorem Statement.<module> MinimaxTesting.Work.Register.<declaration>` with the module and declaration in each link, in the [pinned environment](../ENVIRONMENT.md), Lean 4.37.0-rc1 and Mathlib `31ce06ea`. The combined replay command is `bash scripts/verify.sh theorem Statement.Registers MinimaxTesting.Work.Register.guarantees`. No additional Lean theorem is claimed here. No Lean jobs were run by this reviewer. The coordinator owns the transitive axiom audit, both replays, logs, exit status and clean repeat. They remain pending for every row.

| Claim | Exact module and declaration | Source |
| --- | --- | --- |
| A20-S | [RegisterBounds · stage](../../Statement/RegisterBounds.lean#L37) | `f4c85b9` |
| A20-S | [RegisterBounds · safe_advance](../../Statement/RegisterBounds.lean#L76) | `f4c85b9` |
| A20-S | [RegisterBounds · safe_steps](../../Statement/RegisterBounds.lean#L101) | `f4c85b9` |
| A20-C | [RegisterCost · Count.trial_spec](../../Statement/RegisterCost.lean#L69) | `438d4b0` |
| A20-C | [RegisterCost · Count.step_spec](../../Statement/RegisterCost.lean#L147) | `438d4b0` |
| A20-C | [RegisterCost · Count.stepOps_le](../../Statement/RegisterCost.lean#L157) | `438d4b0` |
| A20-P | [RegisterLoop · run_spec](../../Statement/RegisterLoop.lean#L33) | `7402e7c` |
| A20-P | [RegisterLoop · tape_spec](../../Statement/RegisterLoop.lean#L58) | `7402e7c` |
| A20-P | [RegisterLoop · loop_positive](../../Statement/RegisterLoop.lean#L84) | `7402e7c` |
| A20-W | [RegisterTrials · trial_space](../../Statement/RegisterTrials.lean#L41) | `0420859` |
| A20-W | [RegisterTrials · search_space](../../Statement/RegisterTrials.lean#L98) | `0420859` |
| A20-W | [RegisterSpace · stored](../../Statement/RegisterSpace.lean#L32) | `1f24cdb` |
| A20-W | [RegisterSpace · space](../../Statement/RegisterSpace.lean#L77) | `1f24cdb` |
| A20-W | [RegisterSpace · vector_le](../../Statement/RegisterSpace.lean#L118) | `1f24cdb` |
| A20-W | [Registers · uniform](../../Statement/Registers.lean#L12) | `764983a` |
| A20-S/C/P/W | [Registers · guarantees](../../Statement/Registers.lean#L66), [exact type](../../Statement/Registers.lean#L32) | `764983a` |

**Outcome.** No outstanding objection to the specified eager register calculation. The path cost requires the separate arithmetic, data, oracle and memory models in [A19](A19_runtime_01.md). [T35](T35_radix_01.md) and [T36](T36_coord_21.md) address the decoder and joint polynomial bounds. This audit does not establish the runtime of Lean code or the cost of arbitrary integral evaluation.

## Independent computation

The following Python 3.14.10 code counts individual primitive executions and checks the expanded polynomial without the Lean counters. Run it using `python3` with assertions enabled. The printed columns are $M$, $Q$, operations per advance, largest observed arithmetic result in bits on the four-vector trace and number of termination patterns. Each run checks equality in A20-D for four successive zero vectors and tests an input on the outer safety bounds at $t=3$, with zero entries in the weight array when $M>1$. The probe field for call $j$ is manufactured as $j+1$ to expose any omitted failed call. The schedule uses repeated multiplication. [A19's diagnostics](A19_runtime_01.md#independent-exact-checks) independently check the resulting rational update against normalized vectors. All arithmetic is exact. These finite tests exited 0 and give no universal theorem.

```python
from itertools import product
from fractions import Fraction as F

def step(a,u,v,b,Q):
    count = peak = 0
    counting_trial = False
    M = len(a)
    I = range(M)
    V = max([2,M,Q,sum(a),*b])
    W = V**(4*(M+2)**2)
    def op(x):
        nonlocal count,peak
        assert 0<=x<=W if counting_trial else x>=0
        count += 1
        peak = max(peak,int(x).bit_length())
        return x
    def add(xs):
        z = 0
        for x in xs:
            z = op(z+x)
        return z
    def power(x,k):
        z = 1
        for _ in range(k):
            z = op(z*x)
        return z
    d = add(a)
    D = op(op(d*M)*power(Q,2))
    def pairs():
        return add(add(op(min(b[i],b[j])) for j in I if j!=i) for i in I)
    def X(i):
        return op(op(op(op(M*op(Q-1))*a[i])+d)*b[i])
    def tick(i):
        nonlocal counting_trial
        counting_trial = True
        h = op(op(op(M*power(Q,2)).bit_length()-1)+1)
        k = 0
        for j in reversed(range(h)):
            z = op(k+op(1<<j))
            p = op(M+2)
            m = op(p-1)
            B = op(z*pairs())
            A = op(op(2*Q)*b[i])
            S = add(power(X(i),p) for i in I)
            L = op(power(A,p)*power(X(i),op(p*m)))
            R = op(power(op(max(0,A-B)),p)*power(S,m))
            passed = op(op(B<=A) & op(L<=R))
            zero = op(z==0)
            if op(zero if op(pairs()==0) else passed):
                k = z
        assert k<=M*Q**2
        counting_trial = False
        return k
    def c(i):
        return op(op(op(M*op(Q-1))*tick(i))+add(tick(j) for j in I))
    w = [op(a[i]*op(op(power(M,2)*power(Q,4))+c(i))) for i in I]
    cost = add(op(a[i]*c(i)) for i in I)
    num,den = op(op(u*D)+op(v*cost)),op(v*D)
    assert F(num,den)==F(u,v)+F(cost,D)
    return (w,num,den),count,peak

for M,Q in [(1,1),(2,1),(2,3),(3,4),(4,7)]:
    h = (M*Q**2).bit_length()
    C = h*(12*M**4+36*M**3+82*M*M+58*M)+12*M*M+30*M+8
    assert C <= 100*(M+1)**4*(h+1)
    K = 2*M*M*Q**4
    tests = [(0,)*M,(1,)*M,tuple(1<<i for i in range(M)),(127,)+(0,)*(M-1)]
    trace = [([1]*M,0,1)]
    peak = 0
    for t,b in enumerate(tests,1):
        state,c,p = step(*trace[-1],b,Q)
        trace.append(state)
        peak = max(p,peak)
        a,u,v = state
        assert c==C and 0<sum(a)<=M*K**t
        assert 0<v<=K**(t*(t+1)//2) and u<=t*M*Q*v
        assert M**t*(M*Q**2)**(t*t)<=v
        L = (K-1).bit_length()
        assert max(u,v,t*v) < 2**(L*(t*(t+1)//2+t+1)+1)
        assert sum(a)<=2**(L*(t+1))
    zeros = trace[0]
    for t in range(1,5):
        zeros,c,_ = step(*zeros,tests[0],Q)
        assert c==C and zeros[1]==0 and zeros[2]==M**t*(M*Q**2)**(t*t)
    paths = 0
    for n in range(5):
        for fail in product([False,True],repeat=n):
            paths += 1
            reads = spent = 0
            state = trace[0]
            for j,stop in enumerate(fail):
                reads += j+1
                if stop:
                    break
                state,c,_ = step(*state,tests[j],Q)
                spent += c
            t = fail.index(True) if any(fail) else n
            j = min(t+1,n)
            assert reads == j*(j+1)//2 and state==trace[t] and spent==C*t
    print(M,Q,C,peak,paths)
    d,v = M*K**3,K**6
    st,c,_ = step([d]+[0]*(M-1),3*M*Q*v,v,tests[2],Q)
    a,u,v = st
    assert c==C and 0<sum(a)<=M*K**4 and 0<v<=K**10 and u<=4*M*Q*v
```

```text
1 1 238 66 31
2 1 1964 200 31
2 3 4736 455 31
3 4 17342 932 31
4 7 55680 1790 31
```
