# A query obstruction to tensorising the converse of Theorem 4(i)

**Abstract.** The closed likelihood threshold can put a fixed amount of probability exactly on its boundary. Fix any adaptive procedure of polynomial query depth that returns a valid lower bound for every pair of laws. We construct two pairs that give identical replies to every query the procedure makes, yet have different probabilities at that threshold. A second part of the construction controls the supremum over the comparison law. Extra hypotheses force any comparison law giving a minimum report above $0.989$ to coincide with the one used in the first pair. At rate $\log 5$, the original optimised probability stays at least $0.992$ while the optimised lower bound stays at most $0.989$ for all sufficiently large sample sizes.

## The question and the result

Write $P_n(R,Q)$ for the probability under $R^{\otimes n}$ of
$$
\sum_{i=1}^n \log \frac{r(X_i)}{q(X_i)}\le n\gamma-\log n,
\qquad (r,q)=\left(\frac{dR}{d(R+Q)},\frac{dQ}{d(R+Q)}\right).
$$
Equality counts. On samples with all numerators positive, any zero denominator excludes the sample. The frozen convention includes samples containing zero $r$, a null event under the sampling law.

A procedure chooses a plan from $n,\gamma$ alone. Each query chooses a measurable nonnegative extended-real function $g$ and receives the exact value
$$
\int g(r(x),q(x))\,d(R+Q)(x).
$$
The continuation can be arbitrary, including at an infinite reply. Write $A_n(R,Q)$ for the real output. At each fixed positive rate a single polynomial $B(n+1)^k$ must bound the query depth on every path. Write
$$
V_n(F)=\sup_Q \min_{c\in C_{M_n}} F(R_c,Q),
\qquad M_n=\lceil e^{n\gamma}\rceil .
$$
One $Q$ serves all labels at a given $n$. The indices in $C_M$ are distinct and each has a fixed sampling law. The sets can be nonnested.

**Theorem 1 (proved).** The [frozen existence proposition](../../../Statement/Theorem4/Target.lean) is false. In particular, for any procedure satisfying the depth bound and $0\le A_n(R,Q)\le P_n(R,Q)$ universally, there is a fixed family on a countable discrete space for which, at $\gamma=\log 5$, eventually
$$
V_n(P_n)\ge 0.992,\qquad V_n(A_n)\le 0.989.
$$
Thus even the first required implication between lower limits fails at $\varepsilon=0.992$.

The Lean declaration is [`MinimaxTesting.Theorem4.impossible`](../../../Statement/Theorem4/Result.lean) of type `¬ MinimaxTesting.Theorem4.Target.{u}`. Its proof constructs the displayed separation in the private step `gap` and applies `not_preserves_of_rows`. All proof steps below carry the theorem's label. The [proof map](../verification.md) gives the exact declarations, revision and checks. Decimals denote exact rationals throughout.

## Proof

### How the observation enters a query

Fix a candidate and its depth bound at $\log 5$. For sufficiently large $n$ put
$$
a=\frac{n^{1/n}}5,\qquad
\beta=1-\frac1{5n},\qquad b=\sqrt{\beta^{n-2}},
\qquad D=1+B(n+1)^k,\qquad d=\frac1{10000D}.
$$
All sites described below are distinct points of one discrete countable space. On an atom of positive $R$-mass $x$, put $v=Q\{i\}/x$. The contribution to a query is $x h_g(v)$, where
$$
h_g(v)=(1+v)g\left(\frac1{1+v},\frac v{1+v}\right).
$$
A site with $R$-mass zero contributes its $Q$-mass times $g(0,1)$, with $0\cdot\infty=0$. These identities follow by taking the two derivatives on each atom. On the support of the product sampling law the event is exactly
$$
\prod_{j=1}^n v(X_j)\ge a^n=n5^{-n}.
$$
In particular a zero factor fails. These formulas are checked in `Atoms.query_table` and `Atoms.original_ratios`.

Use one bulk site with masses $\beta,a$ under $R,Q$ respectively. Split the remaining $R$-mass into two groups, each of mass $1/(10n)$. A site with parameter $s\in(0,0.01)$ has ratio
$$
v_+(s)=ab e^s\quad\text{or}\quad v_-(s)=ab e^{-s}
$$
according to its group. Within each group we choose a distribution of unit mass on a principal site and $D$ auxiliary sites. The $Q$-mass at each such site is its $R$-mass times its ratio. We will complete $Q$ on sites with zero $R$-mass.

### Matching even adaptive queries

For one group start with a family of probability distributions $\mu_t$ consisting of unit mass at the varying principal parameter $t$. Maintain an uncountable set $S$ of possible parameters and a list of common auxiliary parameters. To make the average $H(t)$ of one new nonnegative extended-real test common, fix $s\in S$ and consider
$$
(1-p)H(t)+pH(s),\qquad d\le p\le 2d.
$$
For distinct finite values this interval contains a rational. For equal finite values it contains $H(s)$. If either value is infinite it contains infinity because both coefficients are positive. Thus a countable list of possible replies covers $S$. Some reply is attainable on an uncountable subset. There choose a suitable $p=p(t)$ and replace $\mu_t$ by $(1-p)\mu_t+p\mu_s$. This preserves all previously constant averages, even infinite ones.

Keep the principal part from $\mu_s$ as one new auxiliary site and combine the weights on the shared older sites. Equal parameters may occupy distinct sites. After $j\le D$ steps the principal weight is at least $1-2jd\ge0.999$. Each new auxiliary weight lies in $[0.999d,2d]$, and convex combinations keep the older ones in the same interval.

At each step do this for the two groups in succession, retaining a common uncountable subset. First fix the two means of $v_+$ and $v_-$. This fixes the remaining $Q$-mass and hence the entire contribution of the sites with zero $R$-mass. For each subsequent query fix the group averages of $h_g(v_+)$ and $h_g(v_-)$. The bulk contribution is fixed. Consequently the exact answer is determined and the next query along this path is known. If the plan stops early, use vacuous refinements to reach $D$ steps. This argument concerns the construction of inputs. The procedure receives only its own query replies.

The two principal parameters can now be chosen **independently** in the final set, with one common output for every such choice. Choose $t<u$ in that set. Use $(t,t)$ for the high pair and $(t,u)$ for the low pair, in positive and negative group order. The two pairs need not have the same comparison law. The matching argument is `Matching.freeze`, `Matching.paired` and `Bridge.eval_eq`. The completion of both probability tables below justifies every use of the remaining mass.

### The boundary carries a uniform gap

Divide the product of ratios by $a^n$. With only bulk observations it equals $\beta^{-n}$. With one nonbulk observation of signed parameter $s$ it equals $b e^s/\beta^{n-1}$, which is at least one since $\beta^n\le0.9$ and $e^s\ge0.99$. With two nonbulk observations of signed parameters $s,s'$ it is $e^{s+s'}$.

Consider exactly two principal observations and bulk everywhere else, reading the two signs in time order. In the high pair, $++,+-,-+$ pass, the latter two by equality. In the low pair, $--,+-,-+$ fail. In either case those three disjoint patterns together have probability at least
$$
L=\binom n2\,3\left(\frac{0.999}{10n}\right)^2\beta^{n-2}.
$$
For clarity put $p_0=1/(5n)$ and $T=\binom n2 p_0^2\beta^{n-2}$. For $n\ge100$, Bernoulli's inequality gives $\beta^{n-2}\ge0.8$, so $0.0198\cdot0.8\le T\le0.02$. Hence $L=3(0.999/2)^2T>0.011$. The chance of three or more nonbulk observations is at most $(np_0)^3/6$. It follows that
$$
\beta^n+n(1-\beta)\beta^{n-1}+L
\ \ge\ 1-(np_0)^3/6-(T-L)>0.992.
$$
The high pair therefore has probability at least $0.992$, and the low pair has probability at most $0.989$. By the pointwise requirement on the low pair and equality of outputs, the high pair's output is at most $0.989$. See `Signs.comparisons`, `Patterns.zero_one`, `Patterns.two`, `Margins.separation`, `Tails.high`, `Tails.low`, `Realize.high` and `Realize.low`.

### Completing the comparison laws

A gap at one pair alone would leave open the possibility of a better common $Q$. We arrange the remaining sites so that additional sampling laws can enforce the high pair's comparison law, denoted $Q_0$.

For both pairs use three disjoint blocks outside the bulk site. Let $K=90000D$. Choose positive masses by
$$
(w_1/a)^n=3,\qquad (w_2/a)^n=K/10,\qquad
w_3=1-a-w_1-w_2,\qquad m=\lceil 10(w_3/a)^n\rceil .
$$
Eventually $n\ge1000$ and both $n$ and $K$ are at most $1.001^n$, since the query budget is polynomial. Thus $0.2\le a\le0.2002$ and $1\le w_i/a\le1.001$ for $i=1,2$. Substitution gives $1.5\le w_3/a\le2$. In particular $m\le11\cdot2^n$ and $13+K+m\le5^n$.

In a block of mass $w$ use a centre of mass $z=w(1-1/n)$ and leaves of masses $y_j$ summing to $w/n$. Set
$$
C=(w/a)^n,\qquad S_j=Cny_j/w.
$$
The scaled leaf masses must sum to $C$. We choose all of them in $[0.06,0.28]$ as follows.

* The first block contains the two principal sites as leaves. For a prescribed group weight $c$ and signed parameter $s$ the leaf mass is $y=cab e^s/(10n)$. In the first two blocks this gives $0.086Cc\le S\le0.093Cc$, since $0.87\le be^s\le0.93$. For the latter estimate, $0.8\le b^2\le 1/1.196$ follows from Bernoulli's inequality and $1+x\le e^x$, and $0.99\le e^s\le1/0.99$. Each principal scaled mass lies in $[0.25,0.28]$. Split the rest of $3$ equally among nine additional leaves.
* The second block contains the $2D$ auxiliary sites as leaves. Here $C=9000D$ and $0.999d\le c\le2d$, so each scaled mass lies in $[0.06,0.28]$. Split the remaining scaled mass equally among $89998D$ additional leaves. Their common scaled mass lies between $(9000-2\cdot0.28)/89998$ and $(9000-2\cdot0.06)/89998$, within the required interval.
* The third block has $m$ equal leaves. Since $C\ge3$ and $10C\le m<10C+1$, each scaled mass $C/m$ lies in $[0.09,0.11]$.

All centres and additional leaves have zero mass under the corresponding sampling law of the pair. This completes the two probability tables. In each block $C\ge3$ and $h=(1-1/n)^{n-1}\in[0.36,0.375]$. Indeed $e^{-1}\le h\le e^{-1}/(1-1/n)$ by applying $1+x\le e^x$ at $1/(n-1)$ and $-1/n$. The rational bounds follow from $e^{-1}\ge(31/32)^{32}$ and $e\ge(65/64)^{64}$. Therefore $(z/a)^n=C h(1-1/n)\ge1$ and
$$
0.02\le \frac{n z^{n-1}y_j}{a^n}=h S_j\le0.105.
$$
The size and mass checks are `Schedule.eventually_data`, `Leaves.ratio_bounds`, `Leaves.principal`, `Leaves.auxiliary`, `Leaves.last`, `Leaves.of_scale` and `Frame.build`.

### Why changing the common law cannot help

Use the high pair's sampling law as one hypothesis. Add a point mass at the bulk site. Its event has probability one under comparison with $Q_0$, and a competing comparison must give the bulk at least $a$ to achieve any positive probability for this hypothesis.

For every leaf of every block of $Q_0$, add a hypothesis supported on that leaf and its centre, with masses $p$ and $1-p$. Choose $p$ so that
$$
np(1-p)^{n-1}=n z^{n-1}y_j/a^n,\qquad 0.02\le np\le0.12 .
$$
At $p=0.02/n$ the left side is at most $0.02$. At $p=0.12/n$ it is at least $0.12(1-0.12)>0.105$ by Bernoulli's inequality. Continuity gives a solution. Under comparison with $Q_0$ a sample with no leaf observation passes since $z\ge a$. A sample with exactly one passes by equality. These cases have combined probability at least $1-(np)^2/2\ge0.992$. The probability of exactly one alone exceeds $0.011$.

Suppose a competing law gives original probability above $0.989$ for every added hypothesis. Write $Z,Y_j$ for its masses on a given centre and its leaves. If
$$
Z^{n-1}Y_j < z^{n-1}y_j,
$$
all samples with exactly one hit on that leaf fail for the corresponding two-site hypothesis, a contradiction. This includes zero competing masses. Thus every product inequality holds in the opposite weak direction. Write $h_0=\sum_j y_j=w/n$ and $H=\sum_j Y_j$. Summing shows $Z>0$ and gives
$$
H\ge (z/Z)^{n-1}h_0\ge h_0+z(z/Z-1),
\qquad (Z-z)^2\le Z(Z+H-w),
$$
using $z=(n-1)h_0$. Hence each block requires at least its entire prescribed mass. Equality forces $Z=z$, then $Y_j\ge y_j$ for each leaf and equality throughout by summation.

The bulk and the three disjoint blocks already require total mass one. This fixes every site and leaves zero mass outside them. The only possible comparison is $Q_0$. See `Guard.exists_guard`, `Pin.bulk`, `Pin.leaf`, `Block.rigid` and `Force.row`.

### From a finite experiment to one prescribed family

The distinguished hypothesis, the point mass and one hypothesis per leaf use $2+11+K+m\le5^n$ labels. Fill any remaining positions with copies of the distinguished sampling law. At $Q_0$ every label has original probability at least $0.992$. For any $Q$, a minimum reported value above $0.989$ would give original probabilities above $0.989$ for all added hypotheses by pointwise validity. This forces $Q=Q_0$, where the distinguished output is at most $0.989$. The uniform upper bound passes to the supremum without assuming attainment. This is the row argument of `Labels.row` and `Force.row`.

Embed the finite sites into the same countably infinite discrete space at every $n$. Use the fixed index set of pairs $(M,j)$ with $0\le j<M$, and let $C_M$ consist of its $M$ indices of size $M$. Since $M_n=5^n$ is injective in $n$, prescribe all the rows at once, assigning an arbitrary fixed default law at unused indices. No index ever changes sampling law. This is `count_log_five` and `not_preserves_of_rows`, with universe lifts in the formal proof.

The eventual bounds give $\liminf_n V_n(P_n)\ge0.992$ and $\liminf_n V_n(A_n)\le0.989$. This contradicts the first implication of `Preserves` and proves Theorem 1. $\square$

## Computational scope

The conflict is between polynomial query depth, universal pointwise validity and preservation of every original sufficient level. The finite risk inequality and the second preservation implication cannot remedy that conflict. The proof leaves Theorem 4(i)'s original converse intact.

The procedure was allowed exact integral replies and unrestricted scalar processing, storage, precision and query selection within the frozen plan. The obstruction already occurs with those allowances. Charging for numerical accuracy, integrand evaluation, arithmetic or storage imposes further requirements on the same procedure. No positive implementation or numerical evidence is used. The possibly large families of sites and hypotheses belong to the counterexample. Computing the outer supremum is never charged to the procedure. The theorem makes no assertion about other forms of access to the laws, other query budgets or restricted families of experiments.
