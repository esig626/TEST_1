# An exact scalar query lower bound for the minimax identification error

## Abstract

At two labels and two independent observations, no fixed finite number of deterministically chosen adaptive scalar integrals of the observation and its normalized likelihoods suffices uniformly for the finite square-root guarantee. We prove this in a model where the equal mixture is the integration measure and its atom masses are hidden. For a family with d levels, $4(k+2)<d$ rules out k queries. A fixed list of $2d$ queries recovers the exact minimax risk on this family.

## Access and experiment

The unknown label c is a bit. A single draw consists of a level i and a bit b. The level has arbitrary real probability weights w on $d$ indices, independently of c. Given i, the bit equals c with probability $1-r_i$ and differs with probability $r_i$, where $0\le r_i\le1/2$. Denote the two laws by $R_c$. There are two independent draws. Let $e(w)$ denote the [unrestricted minimax risk](../../Statement.lean#L69-L75), with a single measurable randomized rule and no prior on the true bit.

Let $\mu=(R_0+R_1)/2$. One query selects any real function q of a single observation x and the vector $f=(dR_0/d\mu,dR_1/d\mu)$ evaluated there. The response is the exact real number $\int q(x,f(x))\,d\mu(x)$. A deterministic tree of depth k chooses each query using earlier answers, with arbitrary real postprocessing. This covers procedures using at most k queries by padding early stops with zero queries. The tree may know d and the levels r. It has no separate access to w, the raw masses of μ, draws or entire function-valued responses.

## Theorem 1. Separation

Suppose $c_0>0$ and $2(k+2)<c_0 d$. There exist public levels r and one distribution w such that for every depth-k tree there is a distribution v with the same output and $e(w)<c_0 e(v)$. The ratio inequality alone need not imply distinct risks when $c_0>1$. In particular, if $4(k+2)<d$, some choice of the levels makes the condition
$$1-\sqrt{1-e(w)}\le y\le e(w)$$
impossible for a single k-query procedure to guarantee for all w.

**Proof.** Write $p_i(c,b)$ for the bit probabilities above. The mean mass of $(i,b)$ is $w_i/2$. Whenever this is positive the likelihood vector is $(2p_i(0,b),2p_i(1,b))$. Hence each query is a linear functional of w with coefficients fixed once the query is chosen, including when some masses vanish.

The exact risk is
$$e(w)=\sum_{i,j}w_iw_j\min(r_i,r_j).$$
Conditional on two levels, choosing the bit at the more reliable level maximizes success for a uniform auxiliary prior. For equal reliabilities always use the first observation. Indeed when the two error probabilities are $p\le q$, the likelihood differences favoring the first bit are $1-p-q$ on agreement and $q-p$ on disagreement. The resulting rule has equal errors under both labels. The uniform average is a lower bound on worst-case error for every rule, establishing the identity for the minimax problem.

Index the levels by $0,\ldots,d-1$. Set $t_i=(d+2)^{i+1}$, $z_i=1/t_i$, $r_i=z_i^2$, $Z=\sum_i t_i$ and $w_i=t_i/Z$. Each diagonal contribution is $1/Z^2$, and each off-diagonal contribution is at most $1/((d+2)Z^2)$. Thus $e(w)\le 2d/Z^2$.

Run the tree on w. Keep the k query coefficient vectors on this path together with z. There is a distribution v supported on at most $k+2$ indices preserving all these expectations. Indeed on a larger support the columns of the constraints including normalization are dependent. Move along the resulting zero-sum relation until a weight first vanishes and repeat. The matching answers force the same path by induction. Cauchy–Schwarz on the support and the diagonal contributions give
$$d^2/Z^2=\left(\sum_i v_i z_i\right)^2\le(k+2)\sum_i(v_i z_i)^2\le(k+2)e(v).$$
The strict size hypothesis yields the separation. With $c_0=1/2$ the upper endpoint for w is strictly below the lower endpoint for v, since $1-\sqrt{1-e(v)}\ge e(v)/2$.

## Theorem 2. Recovery

There is a fixed nonadaptive tree with $2d$ queries that recovers the risk for all levels and weights in this family.

**Proof.** For each i integrate the level indicator and the indicator of level i and bit one multiplied by the likelihood of label zero. The replies are $m_i=w_i$ and $s_i=w_ir_i$. Return
$$\sum_{i,j}\min(s_i m_j,m_i s_j).$$
This is the risk identity above, including zero weights. No division is needed.

The obstruction is to exact scalar query budgets independent of the known dimension d. It does not exclude methods with an explicit precision scale, a different integration measure disclosing the masses, or randomized success guarantees. Theorem 2 supplies sufficient additional information on this family. No minimality or growth-path conclusion is asserted.

## Verification

[MinimaxTesting.rateAndOracle](../../Statement/RateAndOracle.lean#L32) includes both theorems, source `4a2bb88`, [replay at f2b5fa1](../logs/rate-oracle-f2b5fa1.log). Within `MinimaxTesting.Reliability` the components are as follows.

| Result | Declarations |
| --- | --- |
| Risk and oracle identities | [binary_risk](../../Statement/ReliabilityBinary.lean#L94), [binary_mean, binary_likelihood and binary_value](../../Statement/ReliabilityBinaryValue.lean#L70) |
| Theorem 1 | [sparse](../../Statement/ReliabilitySparse.lean#L65), [separation_at](../../Statement/ReliabilitySeparation.lean#L90), [Plan.trace and blind_trace](../../Statement/ExactTrace.lean#L21), [indistinguishable and lower](../../Statement/ExactObstruction.lean#L47) |
| Theorem 2 | [recovery_cost](../../Statement/ExactTrace.lean#L60) and [recoverPlan_correct](../../Statement/ExactObstruction.lean#L38) |
