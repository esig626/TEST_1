# A Rényi mixture converse for minimax identification on arbitrary measurable spaces

## Abstract

For a finite collection of probability laws, a single randomized decision must identify the true label from independent observations. We prove an attained dual representation for the infimum of the worst-case error and compare it with a converse based on a common mixture of the product laws. Each label may optimize the order and direction of its Rényi divergence separately. The converse is at least one minus the square root of the optimal probability of correct identification. A proof using the randomized posterior rule needs only order two for this last inequality.

## Setting

Let $n\ge1$, $M\ge2$ and let $R_i$ be probability measures on a common measurable space $X$. Write $P_i=R_i^{\otimes n}$. A rule consists of measurable functions $K_i$ on $X^n$ with $K_i\ge0$ and $\sum_iK_i=1$ everywhere. Put $P f=\int f\,dP$ and

$$r=\inf_K\max_i(1-P_iK_i).$$

The error for label $i$ is the sum of the probabilities of selecting every other label. The normalization of the rule gives the displayed form. The unknown label is fixed. Weights in the argument below are optimization variables.

Write $\Delta$ for the closed probability simplex and $Q_w=\sum_i w_iP_i$. For $a>1$ let
$$D_a(P\Vert Q)=\frac{1}{a-1}\log\int (dP/dQ)^a\,dQ$$
when $P\ll Q$, and set the divergence to $+\infty$ otherwise. An infinite moment also gives $+\infty$. For $0<\varepsilon\le1$ write
$$F_a=(1-\varepsilon)^{a/(a-1)}\exp[-D_a(P\Vert Q)],\qquad
G_a=1-\varepsilon^{(a-1)/a}\exp[(a-1)D_a(Q\Vert P)/a].$$
These depend on $(\varepsilon,P,Q)$. An infinite divergence gives zero in the forward term or negative infinity in the reverse term. Define
$$B=\inf\left\{\varepsilon\in(0,1]\colon
\sup_{w\in\Delta}\sum_i\sup_{a>1}
\max\{F_a(\varepsilon,P_i,Q_w),G_a(\varepsilon,P_i,Q_w)\}\le1\right\}.$$

The common auxiliary measure and the summation of binary costs occur in [Polyanskiy and Verdú, equations (34)–(35)](https://arxiv.org/pdf/1309.0141#page=5). For the two directions of the binary comparison see [Bruno, Vandenbroucque and Esposito, Theorem 1](https://arxiv.org/pdf/2601.09550#page=3). We treat the two absolute continuity conditions separately.

## Theorem

For every probability measure $\mu$ dominating all the $R_i$, the minimum in
$$r=1-\min_{w\in\Delta}\int\max_i\left[w_i\prod_{j=1}^n
\frac{dR_i}{d\mu}(x_j)\right]d\mu^{\otimes n}(x)$$
is attained. For every experiment,
$$r\ \ge\ B\ \ge\ 1-\sqrt{1-r}\ \ge\ r/2.$$

### Proof

**Duality.** The attainable error vectors form a nonempty convex subset of $\mathbb R^M$ disjoint from the open orthant consisting of vectors whose entries are all strictly below $r$. Separation gives a linear functional strictly below a separating level on the orthant and at least that level on the attainable set. Each coefficient is nonnegative since a negative coefficient would make the functional unbounded above on the orthant. The functional is nonzero. Normalize its coefficients to sum to one, giving $w$. Testing constant vectors tending upwards to $r$ shows that the normalized separating level is at least $r$. Consequently
$$\sum_i w_i P_i K_i\le1-r$$
for every rule. Conversely the supremum of weighted success for any weights is at least $1-r$, by comparison with the minimum coordinate of each success vector.

The product of the individual densities is a density for the product law, as follows by integration on measurable rectangles and uniqueness of the resulting finite measures. Null sets where individual versions are infinite can be assigned value zero. For fixed weights the largest weighted success is the integral of the pointwise maximum. Splitting ties uniformly gives a measurable rule attaining it, including where all products vanish. This proves the claimed minimum.

**The unrestricted mixture.** If a rule has worst error at most $\varepsilon\in(0,1]$, take $f=K_i$, $P=P_i$ and $Q=Q_w$. For a finite forward divergence, Hölder's inequality with $0\le f\le1$ gives
$$1-\varepsilon\le Pf\le (Qf)^{(a-1)/a}\exp[(a-1)D_a(P\Vert Q)/a].$$
For a finite reverse divergence apply the same argument to $1-f$ with the laws interchanged. This gives
$$1-Qf\le\varepsilon^{(a-1)/a}\exp[(a-1)D_a(Q\Vert P)/a].$$
Each corresponding term is bounded above by $Qf$, also in the infinite cases by convention. The same upper bound holds for the supremum over orders and directions. Summation gives one as an upper bound for every $w$. In particular $1$ is admissible. If some rule had error below $B$, a strictly intermediate positive tolerance would be admissible, a contradiction. Hence $B\le r$, even when the infimum is zero.

**Accuracy.** Use the separating weights $w$ and $Q=Q_w$. Take the posterior rule $L_i=w_i\,dP_i/dQ$ for positive weights and zero otherwise. The weighted densities sum to one $Q$-almost everywhere. Use any fixed decision on the measurable exceptional set so that the rule is normalized everywhere. Put $u_i=P_i L_i$ and $b_i=\exp[-D_2(P_i\Vert Q)]$. When $w_i>0$ the density is bounded by $1/w_i$ almost everywhere and has integral one. Its second moment is positive and finite. Changing measure in $u_i$ therefore gives $u_i b_i=w_i$.

For an admissible $\varepsilon$ set $s=(1-\varepsilon)^2$. The forward constraint at order two yields $s\sum_i b_i\le1$. The square $b_i(s-u_i)^2\ge0$ gives
$$2sw_i\le s^2 b_i+w_i u_i$$
for positive weights. The inequality at zero weights follows directly from nonnegativity. Summation and the separating property yield
$$2s\le s+\sum_iw_i u_i\le s+1-r.$$
Thus $\varepsilon\ge1-\sqrt{1-r}$. Take the infimum. The last inequality in the theorem follows from $(1-\sqrt{1-r})^2\ge0$. This completes the proof.

## Formal correspondence

The single theorem above is [`MinimaxTesting.mixtureProof`](../../Statement/Formal.lean) of type [`MinimaxTesting.MixtureTheorem.{u}`](../../Statement.lean#L122-L129). The proof sources first appeared together at `39492f2` and are unchanged at validation revision `9b2858b`. All entries below are steps inside that proof. Names omit the prefix `MinimaxTesting.`.

| Step | Module | Declaration |
| --- | --- | --- |
| Error vector and final scalar bound | Statement.FormalRules | Experiment.error_eq_sub, Experiment.sqrt_accuracy |
| Separation | Statement.FormalMinimax | Experiment.least_favourable |
| Attained dual | Statement.FormalDual | Experiment.dual |
| Both binary comparisons | Statement.FormalHolder | DecisionRule.contribution_le |
| Full supremum and infimum | Statement.FormalConverse | Experiment.converse |
| Posterior rule | Statement.FormalPosterior | Experiment.posterior_rule |
| Second moment and square | Statement.FormalAccuracy | Experiment.posterior_identity, Experiment.orderTwo_lower, Experiment.accuracy |

The [verification log](../logs/f1-a0bfb55.log) records the exact-type check, permitted axiom list and two replays. [A2](../attempts/A2_refcheck_01.md) records the independent mathematical review. No numerical evidence is used. The theorem concerns the original mixture bound. The cost of evaluating a tensorized expression is a separate question.
