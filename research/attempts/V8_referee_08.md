# V8 · Referee report on exact scalar queries

**Accepted at `b30b89c`.** Both theorems of [W8](../manuscripts/exact-queries.md) agree with the verified statements for deterministic procedures with access to exact scalar integrals. This is a finite query lower bound. The coordinator is responsible for the separate clean replay.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | [V8](../BOARD.md), V8_referee_08 |
| Agent and date claimed | referee, 2026-12-21 |
| Starting revision | `082be229e6b25b91af9819fcef47b3f9cd19db87ead2b4a9b51b7b36f50b33e2`, published at `be6af00` |
| Exact question and method | Reconstruct and challenge `5752cc9`, check revisions against the [frozen problem](../../Statement.lean), the [brief](../BRIEF.md), the source and primary literature. |
| Dependencies and their verification status | [W8](W8_coord_08.md), [I5](I5_construct_07.md), [I6](I6_binary_01.md), [I7](I7_coord_04.md). Joint replay at `f2b5fa1`. |

## Claims reviewed

Let $d,k$ be natural numbers. The [experiment](../../Statement/ReliabilityBinaryValue.lean#L35-L44) has $n=M=2$, levels $r_i\in[0,1/2]$, arbitrary real probability weights $w$ on $d$ indices and a transmitted bit flipped at rate $r_i$ given level $i$. Write $e(w)$ for the [unrestricted minimax risk](../../Statement.lean#L68-L75) at fixed levels. A [plan](../../Statement/ExactTrace.lean#L13-L30) may stop early, uses at most $k$ deterministic adaptive queries and returns one real number. A query integrates any real function of the observation and its two likelihoods under the equal **one-observation** mixture. The weights and atom masses have no separate access channel. Both $d$ and $r$ can be public.

| Claim ID | Label | Statement and scope |
| --- | --- | --- |
| V8-R | proved | For all such $r,w$, $e(w)=\sum_{i,j} w_iw_j\min(r_i,r_j)$. For each fixed query the response is linear in $w$. [Risk](../../Statement/ReliabilityBinary.lean#L94-L105), [query](../../Statement/ReliabilityBinaryValue.lean#L94-L113). |
| V8-S | proved | For every $c_0>0$ with $2(k+2)<c_0d$ there exist $r,w$ such that for every plan there exists $v$ with identical output and $e(w)<c_0e(v)$. For $4(k+2)<d$ some $r$ forces every plan to fail $1-\sqrt{1-e}\le y\le e$ on some weight vector. [Theorem 1](../../Statement/RateAndOracle.lean#L31-L38). |
| V8-U | proved | For every $d$ the same [fixed list of $2d$ queries](../../Statement/ExactObstruction.lean#L32-L45) recovers $e(w)$ for every admissible $r,w$, even when $r$ is unknown. [Theorem 2](../../Statement/RateAndOracle.lean#L39-L40). |

## Attempt history

| Date and revision | Challenge | Finding |
| --- | --- | --- |
| 2026-12-21, `5752cc9` | Read the tie instruction as permitting a data-dependent choice of bit. | At equal error $1/4$, resolving disagreement as zero gives conditional errors $1/16,7/16$. The uniform average remains optimal but this rule loses the equal-error property. A fixed positional tie choice suffices. |
| 2026-12-21, `5752cc9` | Checked public information, early stops and distinctness. | Requested deterministic scope in the abstract, real probabilities, zero padding, explicit public dimension and a qualification for $c_0>1$. At $d=1,k=0,c_0=5$ only one probability vector exists. Neither theorem requires a change. |
| 2026-12-21, `b30b89c` | Rechecked all statements, arguments, links and the source map. | Choosing the first observation on ties resolves the equal-error issue. All scope qualifications are present. No outstanding objection. |

## Independent audit

**Testing.** Conditional on the two levels, order their error probabilities as $p\le q$, retaining the first observation on ties. At agreeing bits the likelihood advantage of their common label is $(1-p)(1-q)-pq=1-p-q$. On disagreement the advantage of the bit from the less noisy observation is $(1-p)q-p(1-q)=q-p$. Each difference is nonnegative even at $p=0$ or $q=1/2$. The average success of any randomized decision at that outcome is bounded by the larger likelihood times the prior weight $1/2$. The specified single rule attains this bound everywhere, with error $p$ under either true label conditional on those levels. Its worst error therefore equals the optimal average error. The level probabilities yield V8-R, including ties and zero masses. The auxiliary average does not change the fixed-label problem.

**Information.** For bit probability $p_i(c,b)$, the equal mean puts $w_i/2$ on $(i,b)$. At positive mass, the normalized densities are $2p_i(c,b)$. At null atoms every finite-valued integrand has zero contribution. Thus a fixed query $Q$ has coefficient
$$
a_i(Q)=\tfrac12\sum_{b=0}^1 Q((i,b),(2p_i(0,b),2p_i(1,b))).
$$
This linearity holds for each chosen query. The overall adaptive output can be nonlinear. Real encodings on smaller domains are a genuine scope issue. For instance, a coefficient vector with entries linearly independent over the rationals distinguishes every pair of rational probability vectors. Here admissible alternative weights range over the real simplex.

**Separation.** Put $A=d+2$, $t_i=A^{i+1}$, $z_i=1/t_i$, $Z=\sum t_i$, $w_i=t_i/Z$, $r_i=z_i^2$. The threshold forces $d>0$ and hence $0<r_i\le1/9$. The scaled contribution for pair $(i,j)$ equals $A^{-|i-j|}$. Thus
$$
Z^2e(w)\le d+d(d-1)/A\le2d.
$$
Run any fixed plan on this $w$. Include a constant row, the row $z$ and the coefficient rows of its realized queries, padding unused slots with zeros. In the simplex of weights matching these values choose one of minimal support. On more than $k+2$ atoms there would be a nonzero null vector supported on those atoms with both signs by the constant row. Subtracting a positive multiple up to the first vanishing coordinate would reduce support, a contradiction. This works at $k=0$ and with dependent rows. Matching earlier replies makes the next deterministic query the same, however discontinuous the selector. The [formal trace](../../Statement/ExactTrace.lean#L21-L47) supplies sufficient queries to force equality of outputs. The alternative $v$ may depend on the plan.

The matched $z$ row gives $\sum v_i z_i=d/Z$. Squaring and using Cauchy–Schwarz on the support gives $d^2/Z^2\le(k+2)\sum(v_i z_i)^2\le(k+2)e(v)$ by nonnegative cross terms. Hence $e(w)/e(v)\le 2(k+2)/d<c_0$. For $c_0=1/2$ a common acceptable answer would satisfy $e(v)/2\le1-\sqrt{1-e(v)}\le y\le e(w)<e(v)/2$. The [formal proof](../../Statement/ExactObstruction.lean#L60-L74) uses [the elementary square-root comparison](../../Statement/FormalRules.lean#L131). No conclusion at equality of the size threshold is needed.

**Recovery.** The first $d$ replies are $w_i$. Integrating label zero's density over $(i,1)$ returns $R_0\{(i,1)\}=w_ir_i$. Thus the two products inside each minimum share the nonnegative factor $w_iw_j$, giving the risk without division. Both lists in `recoverPlan` are independent of the replies. If $r$ is public then normalization already determines the last weight after $d-1$ mass queries. The $2d$ count makes no claim of minimality.

### Primary comparisons

* [Goela and Raginsky, Lemma 4, equations (33)–(36)](https://arxiv.org/pdf/1809.05073#page=9) decompose two parallel binary symmetric channels. The equal-prior bit error follows as $pq+\min(p(1-q),q(1-p))=\min(p,q)$. Their parameterization excludes $(0,0)$, where the error is zero directly. [Corollary 2, equation (41)](https://arxiv.org/pdf/1809.05073#page=11) gives the corresponding mixture of parallel channels. Equal conditional errors of the fixed rule justify the minimax step here.
* [Bayer and Teichmann, Corollary 2 and Remark 2, p. 3](https://arxiv.org/pdf/math/0502473#page=3) directly give the support reduction by retaining the $k$ coefficient functions, $z$ and $1$ on a finite space.
* [Hinrichs, Novak and Woźniakowski, equation (1) and discussion, p. 3](https://arxiv.org/pdf/1106.2945#page=3) describe adaptive choice of linear functionals and arbitrary postprocessing. Their worst-case formulation uses a norm ball. [Nelson, Nguyễn and Woodruff, Theorem 13, p. 12](https://arxiv.org/pdf/1206.5725#page=12) analyze additive norm estimation for a fixed linear map on real vectors. Neither result supplies the specific adaptive multiplicative separation for this quadratic risk on a probability simplex. No priority claim is made.

## Tightness, cost, impossibility and recovery

The [supplied mixture argument](../reference/mixture_proof.tex) and [F1](W1_coord_01.md) concern the full optimized mixture of product laws. Its finite guarantee is the benchmark used here. The equal mean used for query access fixes no label weights, orders or directions in that optimization. V8-S shows that the permitted finite answers can conceal incompatible intervals for test 1. Every successful procedure must distinguish such inputs. V8-U supplies sufficient information on this family. The two results do not identify a minimal sufficient summary.

At fixed $n=M=2$ the hidden weights have $d-1$ degrees of freedom with $d$ unbounded. The lower bound counts exact scalar calls and grants unrestricted postprocessing. The displayed recovery uses $2d$ calls and $d^2$ terms, with $O(d)$ real storage to retain the two lists and sum sequentially. It has no optimization. The cost of individual integrals and finite-bit arithmetic is outside the model. Precision-dependent budgets, other access disclosing masses and procedures with random failure allowances remain open here.

For both $\lceil e^{n\gamma}\rceil$ and $\lceil n\gamma\rceil$, the fixed experiment yields no scaling theorem, no liminf or limsup assertion for either error or success exponents and no rate-set or boundary claim. Tests 2–4 and sample-size implications cannot be inferred from the obstruction. See [I16](I16_agree_05.md) for a separate investigation of growth paths.

## Formal verification

| Claims | Exact Lean type, module and declaration | Source and reproduction | Archived result |
| --- | --- | --- | --- |
| V8-R, V8-S, V8-U | [`Statement.RateAndOracle`, `MinimaxTesting.rateAndOracle`](../../Statement/RateAndOracle.lean#L12-L47). The second conjunct contains [`Reliability.obstruction`](../../Statement/ExactObstruction.lean#L76-L87), with V8-R in its dependencies. The third separately quantifies over fixed lists of linear probes. | `4a2bb88`, replay at `f2b5fa1`. `bash scripts/verify.sh theorem Statement.RateAndOracle MinimaxTesting.rateAndOracle`. [Pinned environment](../ENVIRONMENT.md), Lean 4.37.0-rc1. | [Archived log](../logs/rate-oracle-f2b5fa1.log) committed at `42003a9`. Frozen inputs checked. Only `propext`, `Classical.choice`, `Quot.sound`. Lean accepted and Lean4Lean checked 33,114 declarations. Exit 0. |

I compared the 13 local Lean files reached by following `Statement` imports from the joint declaration. Their contents agree at `4a2bb88`, `f2b5fa1` and `b30b89c`. The archived log records unrelated worktree changes. I inspected the log and source without starting Lean jobs. The clean repeat belongs to the coordinator.

## Independent diagnostic

No numerical claim is needed for the proof. The following Python 3 check compared conditional errors with direct enumeration of the optimal uniform-prior error for 270 three-level cases. It also checked one adaptive pair at $d=17,k=2$ by matching the residual $z$ moment on its two extreme remaining levels. The program printed `270 4` and exited 0.

```python
from fractions import Fraction as F
from itertools import product

def risk(w, r):
    return sum(a*b*min(p,q) for a,p in zip(w,r) for b,q in zip(w,r))

def check(w, r):
    x = list(product(range(len(w)), range(2)))
    mass = lambda c,i,b: w[i]*(r[i] if b!=c else 1-r[i])
    bayes, error = 0, [0,0]
    for (i,b),(j,a) in product(x,repeat=2):
        m = [mass(c,i,b)*mass(c,j,a) for c in (0,1)]
        bayes += min(m)/2
        chosen = b if r[i]<=r[j] else a
        error[1-chosen] += m[1-chosen]
    s = [mass(0,i,1) for i in range(len(w))]
    recover = sum(min(h*b,a*g) for a,h in zip(w,s) for b,g in zip(w,s))
    assert error[0] == error[1] == bayes == recover == risk(w,r)

count = 0
for a in product(range(4),repeat=3):
    if sum(a)==3:
        for b in product(range(3),repeat=3):
            check([F(x,3) for x in a],[F(x,4) for x in b])
            count += 1

d = 17
t = [19**i for i in range(1,d+1)]
w,z = [F(x,sum(t)) for x in t], [F(1,x) for x in t]
r = [x*x for x in z]
def path(u):
    return u[0],u[1 if u[0]>0 else 2]
h = lambda u: sum(a*b for a,b in zip(u,z))
m = 1-w[0]-w[1]
u = (h(w)-h(w[:2])-m*z[-1])/(z[2]-z[-1])
v = w[:2]+[u]+[0]*(d-4)+[m-u]
assert min(v)>=0 and sum(v)==1 and h(v)==h(w) and path(w)==path(v)
assert 2*risk(w,r)<risk(v,r)
check(w,r)
check(v,r)
print(count, sum(x>0 for x in v))
```

## Outcome

I accept [the revised manuscript](../manuscripts/exact-queries.md) at `b30b89c` within V8-R, V8-S and V8-U. No mathematical objection remains. The coordinator should attach the clean replay to [W8](W8_coord_08.md) before validation. The broader research question remains open.
