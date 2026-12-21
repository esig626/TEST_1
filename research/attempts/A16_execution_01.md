# Independent audit of the capped estimator on finite random tapes

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [T23](T23_allcells_02.md) · [T24](T24_coord_15.md) · [T25](T25_tapes_01.md) · [T26](T26_coord_16.md)

## Assignment and history

| Field | Entry |
| --- | --- |
| Attempt ID and board item | A16_execution_01 / A16 |
| Agent and date claimed | execution, 2026-12-21 |
| Starting revision | `a8247cef8eeb8e4cdfc8db20f571ee257465671f8210d77462fe6354acf27024`, published at `4bb1b45` |
| Exact question and method | Reconstruct and challenge the finite tape execution, unconditional output laws, coupling and confidence claims. Check the exported types, costs, primary sources and independent exact diagnostics. |
| Dependencies | Frozen [problem](../../Statement.lean), [F1](F1_formal_01.md), [X2 and P1](../manuscripts/fourier.md), [I3](../manuscripts/mixture-gap.md), [A13](A13_arithmetic_01.md), [A15](A15_coupling_01.md), [T22](T22_allcells_01.md). The coordinator handles all Lean jobs. |

**Disposition.** No unresolved mathematical objection to the statements within the scope below. The audit covers the [combined export](../../Statement/Computation.lean#L87-L98) at `46391183f3f36a29d6eaf2aac7d5a4d5a622d1634e93b7ec46aabc2cf3bf55a0`. Source comparison with the listed component revisions gave empty diffs for the reviewed modules. T24 and T26 had assignment templates at the time of inspection. The statements audited here are their Lean types. All mathematical claims in this record are **sketch** pending the required verification. The diagnostics are independent finite checks.

| ID | Label | Claim and challenge, 2026-12-21 | Result |
| --- | --- | --- | --- |
| A16-J | sketch | `790d112`. For every array of finite probability vectors, one family of measurable maps gives all specified marginals. For each subsequent fixed set of data meeting `ValidLaw`, the confidence conclusion holds. | No independence is needed. The good event can vary with those data. |
| A16-O | sketch | `56cf207`. Every finite capped proposal run under the hypotheses below has a finite terminal law after adding a failure atom. The silent and positive cells yield valid laws. | Zero mass, duplicated outputs and nonzero payoffs on failure cause no defect. |
| A16-T | sketch | `a293365`. For all natural $B,H,R$ and any `Tree α B H` with $α$ in `Type`, the bit count and all terminal test identities hold. The ideal comparison additionally assumes `widths` and a $[0,1]$ test. | Equality with an ideal law conditioned on survival would fail. No such equality is used. |
| A16-E | sketch | `a8247ce`, `93489e9`, `5ccc5b0`. Positive integer rows realize the recursive subweights. At every supplied positive-scale cell one tree simultaneously realizes all tests at its designated cap and satisfies the bit and validity bounds. | The result specifies the law of the accumulated cost. The statement alone does not identify all internal histories or the cost of evaluating each row. |
| A16-C | sketch | `4639118`. Given the additional access and implementation assumptions below, a single trajectory admits polynomial cost in $n,M,b,L$ outside the oracle. | Arbitrary code orders, exact real inputs, full trees, all tapes and all cells at once have no such cost guarantee from this theorem. |

## A16-J. Probability space and quantifiers

For a length $t$ probability vector $w$, $t>0$. Put $s_i=\sum_{j<i}w_j$. Partition $[0,1)$ by $[s_i,s_{i+1})$ and set the map to zero outside. Empty intervals receive zero mass, even at repeated endpoints. The map is measurable. Any finite union of fibers has exactly the sum of its weights under restricted Lebesgue measure. An ordering other than this one gives the same marginal statement. The Lean proof constructs intervals by finite insertion. In particular, repeated *reported values* do not identify distinct indices.

In [Coupling](../../Statement/AllCellsCouplingTests.lean#L20-L38) the arrays of sizes and weights for all natural pairs, including the invalid pairs, precede the existential maps. The maps precede $L$, the risk and mixture arrays, bad sets and outputs. The theorem gives a choice for each entire array. It imposes no measurability in the weight vectors. With fixed subsequent data the preimages of bad subsets are measurable and the output functions are measurable coordinatewise. Invalid pairs can use a singleton. A positive integer $L$ and valid cells $n\ge1,M\ge2$ give
$$
 K=2Ln(n+1)M(M+1),\qquad
 \sum_{n\ge u,M\ge v}\frac2{K(L,n,M)}=\frac1{Luv}\quad(u\ge1,v\ge2).
$$
Indeed $1/(k(k+1))=1/k-1/(k+1)$. Subadditivity yields the same upper bound on the union. Its complement at $u=1,v=2$ works with probability at least $1-1/(2L)$. The limit $u\to\infty$ at $v=2$ gives a single row cutoff almost surely. Thus both growth laws and all positive real rates share a null set, since each path eventually uses valid cells. This does not use a union over real rates or an assumption of independence. [T22](../../Statement/AllCellsTests.lean#L130-L148) also works for arbitrary supplied couplings with the required marginal failure bounds. T23 constructs one coupling.

Quantifier stress test. For one valid cell take identical weights on $t\ge K/2$ indices with a common approved output. Each singleton is admissible as a bad set. For every sampled index some such set contains it. Therefore a single event avoiding all possible future choices of bad sets would fail, even though the choice of maps works for each fixed set. One must also keep the experiments and their numerical inputs fixed per cell across rate comparisons. Randomly selecting an experiment or its replies after seeing the tape falls outside this argument.

## A16-O. Completing a subprobability

[Discrete](../../Statement/OutputLaw.lean#L11-L13) is a finite sum of nonnegative weights, without a mass restriction. For an outer list $(u_i,z_i)$ and inner lists $(v_{ij},y_{ij})$ at $z_i$, the composed functional on a test $f$ is $\sum_{i,j}u_i v_{ij} f(y_{ij})$. This establishes closure under finite composition, including empty or zero-weight lists. Deterministic maps only change the listed values. No measurability on the whole real state space is needed for these finite sums.

For any natural cap and integer scales the retention factors are nonnegative and at most one. The backward kernel at zero length is a point at the empty word. For positive lengths take the two successive finite mixtures and the two retention factors at that stage, then prepend the chosen letter. The endpoint law needs nonnegative base and tilt scale. The outer pair mixture needs a decoded proposal with base in $[0,1]$ and positive pooled mass. The resulting draw has a finite representation. The recursion adds the stage cost at the **old** weight and decoded vector, then uses the updated weight. Repeating the composition gives a finite functional $F$ on the terminal accumulator for arbitrary fixed state updates and costs. Substituting a test indicator recovers `Cap.run`. For the decoded positive proposal the all-true ideal test has mean one by normalization. [Cap.run_bound](../../Statement/CapRun.lean#L17-L20) bounds the corresponding capped mean by it, hence $0\le F(1)\le1$. This second step is essential. For instance $F(f)=2f(0)$ satisfies `Discrete` alone.

Give the failure symbol $\bot$ mass $1-F(1)$, including when zero. For any [Reports](../../Statement/OutputReport.lean#L16-L17) law of an output $Z$ and any real $h$ on optional outputs,
$$
 \mathbb E h(Z)=h(\bot)+F\bigl(y\mapsto h(\mathrm{some}\ y)-h(\bot)\bigr).
$$
Subtract the constant $h(\bot)$ before applying the definition. Thus `Reports` plus normalization fixes the entire output distribution and permits duplicate indices. The probability of either rejection or an accumulator failing `ok` is $1-F(\mathbf1_{\rm ok})$. A legitimate zero differs from the failure symbol, even when both yield numeric score zero. The bad set uses the optional value before that conversion.

For a frozen experiment with **all** off-diagonal letter overlaps zero, `silent` allows every natural $L$ and produces a singleton with value zero and empty bad set. It needs no prefix approximations. For positive overlap, `cell` uses exactly the same inputs, constants and event as `bit_cell` below. The defect bound from [finite_bits](../../Statement/FiniteBits.lean#L17-L43) implies `ValidLaw` by applying the preceding identity and the first component of [good](../../Statement/SamplingRisk.lean#L13-L16). This construction certifies finite representability even before building the tape tree.

## A16-T. Full finite tapes and early returns

Each node fixes the weights, prefix function, positive total $T$, and width $a\le B$ before its own random block. Prefix lookup chooses the first cumulative endpoint strictly above the accepted integer. Zero increments are skipped. The subtree can use the history of selected indices. No dependence on unobserved blocks, rejected trial values or past retry counts is passed to the child by `Tree.run`. A leaf is allowed at any remaining depth.

A block contains $R$ trials with $B$ bits each. Each used width-$a$ tape has $2^{R(B-a)}$ extensions. Splitting a complete tape at the first block leaves an independent uniform suffix, also at an early leaf. Choosing the first acceptable ticket or flagging rejection, then integrating the child test over that suffix, yields
$$
 V_t(f)=\sum_i q_i V_{t_i}(f),
$$
where $q_i$ is the actual unconditional fraction of row tapes yielding $i$. The leaf value is $f(y)$, with zero extension on rejection. This is exactly `Tree.capped` for every real test, regardless of the relation between $T$ and $2^a$. For arbitrary flag payoffs use A16-O's constant subtraction. Counting indicators and multiplying by $2^{HBR}$ gives the exact terminal counts. Each visited row charges $a$ times the number of tested trials, including rejected trials up to the cap. The charge is at most $BR$, and at most $H$ rows are visited. For $H=0$ the root is a leaf. At $R=0$ a node always fails and a leaf still returns. When $a=0,T=1,R>0$, success costs zero bits.

If $T\le U=2^a$, counting by the first success gives
$$
 q_i=\frac{w_i}{U^R}\sum_{j=0}^{R-1}(U-T)^j U^{R-1-j}
     =\frac{w_i}T\left[1-(1-T/U)^R\right].
$$
Under `widths` also $U\le2T$ in every row. The bracket lies in $[1-2^{-R},1]$. Every ideal leaf probability is multiplied by the product of retentions on its path. For $0\le f\le1$ this yields $0\le V_t(f)\le I_t(f)\le1$ and $I_t(f)-V_t(f)\le 1-(1-2^{-R})^H\le H2^{-R}$. This last calculation is an independent derivation of the additive bound. Dropping the lower width assumption would permit $a=0,w=(1,1)$, which always picks index zero for $R>0$. Dropping the upper one would permit $T=1,a=2,R=1$ with failure $3/4>1/2$. A negative test at a leaf of positive but reduced probability reverses domination. Conditioning an entire run on no rejection reweights the histories unequally, as the diagnostic shows.

## A16-E. From an integer row to a cell

[IntegerRow](../../Statement/CountsRows.lean#L15-L18) gives integer masses $w_i=D f_i$ and total $T=Dx=\sum_{i\in S}w_i$, with $p_i=w_i/T$ and $\lceil\log_2 T\rceil\le B$ when $x>0$. Use any bijection onto $S$ and the integer cumulative sums in that order. The exact floors recover these integers. For positive $x$, [tape_row](../../Statement/CapRows.lean#L11-L19) and A16-T give $q_i=\mathrm{retain}(R,D,x)p_i$. A zero $p_i$ cannot lead to a selected index and permits a dummy leaf. A zero-total row cannot be sampled at positive mass. In particular, the convention `keep R 0 = 1` gives no operational rule for sampling that row.

The [backward recursion](../../Statement/BitBack.lean#L18-L52) requires a positive table entry, the prescribed step rows, and realizable continuations for every word. At a positive transition the chosen group mass and predecessor entry are both positive. Draw the group at scale $D^{m+1}$ for $m+1$ remaining letters and a letter at scale $D$, then prepend it to the length-$m$ continuation. Incompatible predecessors have zero transition mass. Each letter adds two calls. A positive endpoint choice at scale $W$ supplies the starting positive table entry. At scale $2W$ a positive ordered pair has distinct coordinates and positive endpoint total because its unnormalized mass is exactly half that total. No diagonal row certificate is needed beyond the outer choice.

In [realize_run](../../Statement/BitRun.lean#L41-L48) the assumptions are $J>0$, positive proposal mass and `Rows P e s J`. A separate decoding premise is unnecessary for this representation of the stated recursion. It accepts arbitrary fixed updates, costs, initial simplex weights, real initial accumulator and natural $R,N$. Zero iterations need a leaf. For the inductive step every decoded vector has a realizable continuation by the induction hypothesis. Add the pair, endpoint and $2n$ backward calls. The result is one tree of depth at most $N(2n+2)$ for which equality holds for **all** terminal tests at this $R$. There is no claim of one tree for all caps.

In [bit_cell](../../Statement/BitCell.lean#L37-L69) take any `Experiment X n M` in universe $u$, $b\in\mathbb N$, integer $L>0$, distinct $i,j$ with one-letter overlap under the mean law at least $2^{-b}$, and any fixed family of code bijections indexed by ordered pairs. For **all** pairs require `close`, namely exact endpoints and absolute error at most $2^{-s}$ at every integer prefix from zero through $C$. Require dyadic values on the $2^{-s}$ grid in $[0,1]$ for **off-diagonal** pairs. Values beyond $C$ are unused. With $\ell(k)=1+\lfloor\log_2 k\rfloor$ for positive $k$, the constants are
$$
\begin{aligned}
 Q&=440M^3,\quad\eta=1/Q,\quad J=nQ,\quad\beta=J/(J+1),\\
 g&=\ell(Q)+(n+2)\ell(M)+bn,\quad d=Jg,\quad C=(d+2)^M,\\
 s&=\ell(6n)+M\ell(d+2)+g,\quad D=2^s+2C,\quad W=D^n(J+1)^{nd},\\
 N&=M^2Q^3+2KQ^2,\quad H=N(2n+2),\quad R=\ell(KH),\\
 B&=1+n(s+2+M\ell(d+2))+nd\ell(J+1)+(n+2)\ell(M).
\end{aligned}
$$
The proposal $P$ uses corrected prefix differences. The optimizer starts uniformly with accumulator zero, uses `roundGain`, step size $\eta^2/M$, and cost equal to the current weighted mean gain. With $A=P.\mathrm{mass}$, the terminal law is $F$ from these $N$ capped draws. On a successful return $y$ the numerical output is $z=\max(0,A(y/N)-44\eta A)$, with zero on rejection. The event uses `good E A η (y/N)` before testing the score.

[finite_bits](../../Statement/FiniteBits.lean#L17-L43) supplies mass positivity, rows and $1-F(\mathbf1_{\rm ok})\le 2/K$. The loss consists of at most $1/K$ from ideal sampling and at most $H/2^R\le1/K$ from the cap. Reindexing uniform tapes by any bijection preserves all means, hence yields `Reports` and the same `ValidLaw` by A16-O. The four conclusions for a single tree are its per-tape bit bound, equality of capped tests, reporting law, and validity for this experiment's frozen risk and full optimized mixture. The fair vector has $2^{HBR}$ indices. The optional accumulator distribution coincides with that of `cell` by the identity for arbitrary $h$, even though their index sets can differ.

The joint [computation](../../Statement/Computation.lean#L87-L98) exports the component statements as conjuncts. To obtain the array corollary, fix $L>0$ and one experiment per valid cell with its inputs. Choose the singleton in the zero case or the fair index law in the positive case. Use arbitrary singleton laws at invalid indices and apply A16-J to those fixed arrays. This is a direct instantiation of the conjuncts. The type does not itself quantify one family of experiment-specific trees followed by the joint event. Only the finite indices require a common probability space. The sample spaces may depend on the cell, subject to the shared universe. The random bits estimate a score and do not change the definition of the admissible decision rules.

## Tightness, limits and sample sizes

Write $r=e_n^\star$, $b_*=E.\mathrm{mixtureConverse}$, $c=1-1/(M+2)-1/(4M)\ge5/8$ and $h(t)=1-\sqrt{1-t}$. [Approved](../../Statement/ScorePrecision.lean#L12-L13) requires **some** Fourier cell with the same $n,M,r,b_*$ and score $t$ satisfying $0\le t-z\le r/(4M)$. Its witness need not be the specified experiment in the output type. This distinction affects claims of numerical approximation to a particular Fourier score. [T27](T27_coord_17.md) addresses that stronger statement. The following consequences require only the matched risk and mixture.

| Test | Full optimized mixture against $r$ | Realized score against $r$ and the mixture |
| --- | --- | --- |
| Finite | [F1](F1_formal_01.md) gives $h(r)\le b_*\le r$. | On the joint confidence event, $h(r)\le z\le r$, $h(b_*)\le z\le1-(1-b_*)^2$, $cr\le z$ and $1-z\le9(1-r)/4$. |
| Error exponent | For each of the exponential and linear grids, lower and upper limits agree with $r$. | On each grid the lower and upper limits agree with both $r$ and $b_*$. |
| Success exponent | [I3](I3_formal_02.md) permits a factor-two loss on the exponential grid. The linear grid has both limits zero by the $1/M$ floor. | Both lower and upper limits agree with $1-r$ on the exponential grid, even across the mixture gap. On the linear grid they all vanish. |
| Rates and boundaries | The two rate sets match those of $r$ on the exponential grid and separately on the linear grid. | Each grid preserves both sets including all boundary points, with no interval hypothesis. Convergence to any real value agrees for $r,z$. |

For the finite comparisons apply [bounds](../../Statement/AllCellsTests.lean#L33-L54) to the witness. In particular $1-t\le2(1-r)$ and $r/(4M)\le(1-r)/4$ by the uniform success floor. Where $r>0$, $r/z$ and $r/b_*$ are bounded by two. Also $(1-z)/(1-r)\le9/4$. The corresponding normalized log differences vanish. Errors equal to zero agree exactly and use $+\infty$ for the exponent. Since $M\to\infty$ on both grids, $0\le r-z\le 1-c\to0$. These asymptotic claims hold jointly almost surely for every $\gamma>0$ by the single cutoff in A16-J. The simultaneous finite confidence event has the specified lower probability. Neither a realized zero nor a nonrejected output supplies an independent certificate of validity.

For every $\varepsilon\in(0,1)$ on that confidence event, on either grid or any path of label counts restrict to $n\ge1,M\ge2$. Rearranging the displayed inequalities gives the inclusions
$$
 \{z\le c\varepsilon\}\subseteq\{r\le\varepsilon\}\subseteq\{z\le\varepsilon\},\qquad
 \{z\ge1-\varepsilon\}\subseteq\{r\ge1-\varepsilon\}
 \subseteq\{z\ge\max(c(1-\varepsilon),1-9\varepsilon/4)\}.
$$
The score gaps are $(1-c)\varepsilon$ and $\min((1-c)(1-\varepsilon),5\varepsilon/4)$, respectively. Requiring membership at every later valid index preserves inclusions. An empty necessary set excludes the target. An empty sufficient set can be inconclusive. The first qualifying size may differ from the first permanent size. Neither the existence of either size nor a uniform separation in sample indices follows.

## A16-C. Cost and limits of the construction

The finite tree argument is existential. `realize_row` uses `Fintype.equivFin` and `Random.accumulated`, with no bound on evaluating these functions. `Realizes` quantifies a tree satisfying test equalities at a fixed cap. The exposed type gives no nodewise order, branching bound or `widths` proof for that witness. Its construction uses valid widths. `bit_cell` separately gives the bit bound on every tape. Materializing its fair law would require $2^{HBR}$ indices. A literal T24 nested expansion before coalescing or removing zeros has up to
$$
 [M^2(nd+1)^2((d+1)^2 C)^n]^N+1
$$
terminal indices, including the flag. At branching bound $C_*=\max(M^2,(nd+1)^2,(d+1)^2,C)$ a full tree needs up to $\sum_{j=0}^H C_*^j$ nodes. T23 alone allows arbitrary real masses and even a non-dyadic probability $1/3$. A deterministic function of a fixed finite number of independent unbiased bits has dyadic masses, so this general interval construction cannot imply a bounded fair-bit implementation for every finite law. For the particular dyadic tape laws, a common infinite sequence of independent bits can supply the first $HBR$ bits to each cell, ordered in the declared blocks. This is another valid coupling by T22. Computing a cell requires only its finite prefix. Neither construction evaluates the infinite array in finite time.

For an efficient **single trajectory**, add the following assumptions and choices, outside the Lean complexity claims.

1. Use a fixed deterministic oracle for the one-observation prefix of the joint density code under the mean law. Inputs describe the pair, grid and prefix index. [cdf_bins](../../Statement/Pushforward.lean#L74-L76) identifies the integral. Supply dyadic replies at precision $s$ or round rational answers of $O(s+1)$ bits at absolute error $2^{-s-1}$ by [Counts.rounding](../../Statement/CountsRounding.lean#L84-L91). If averaging component queries, each mean-law query can instead use $M$ component queries with shared dyadic denominators. The cost of evaluating the densities, exact threshold decisions at atoms and certified integration is separate. All answers must correspond to a fixed function before sampling. Diagonal replies can be completed mathematically. They are never sampled.
2. Supply either an exact zero certificate or a distinct positive witness at scale $b$. Given the promise of zero or overlap at least $2^{-b}$ somewhere, query each off-diagonal overlap to error $2^{-b-2}$. A reply at least $3\cdot2^{-b-2}$ gives a witness at scale $b+1$. If none reaches this threshold the promise gives zero. Without such a promise the search may need arbitrarily large $b$ or remain undecided at zero.
3. For each off-diagonal pair use [an order](../../Statement/ConvolutionPair.lean#L48-L100) with its two digits most significant, then use the natural index order on the within-group choices. The integer prefix is the clamped difference of two corrected endpoints by [Counts.interval](../../Statement/CountsPrefix.lean#L43-L59). This avoids enumerating $C$ letters. Replacing the arbitrary bijection in the proof by this order preserves the test identities by the same row argument. The lookup requires one endpoint and at most $\lceil\log_2 C\rceil$ interior probes. Similarly use cached cumulative sums for all other rows. Choose the child on demand and generate independent fair bits for that row. Repeated queries at the same cell must retain one output or its tape to represent a single fixed array. Repeated fresh trials demand a separate probability budget if all results are reported.
4. Share all intermediate products and gain comparisons. Use integer arithmetic with [A13-G](A13_arithmetic_01.md) and [A15-C](A15_coupling_01.md). Calculate the score on a successful run. The event `bad` is for analysis, since `good` mentions the unknown risk and mixture. The failure flag detects only rejection. Repeating until the flag disappears can change the law.

A conservative count follows with indexed arrays, schoolbook arithmetic and on-demand bits. Put $a=d+1$, $S=nd+1$, $I=1+M\ell(d+2)$ and
$$
 P_0=B+\ell(N)+\ell(K)+1,\qquad
 u=\ell(2M^2Q^4),\quad p=M+2,\quad
 Z=p^2(P_0+Nu)+N^2u.
$$
All $M^2$ preparations require $O(M^2a^2)$ endpoint calls and at most $O(M^2(n+1)S^2a^2)$ arithmetic operations on table entries. At each iteration scan at most $M^2+S^2+na^2$ non-letter slots. Bisection on each letter costs $O(I)$ additional prefix calls. Word decoding needs $O(nM)$ coordinates. The conditional support may be sparse but these counts require no sparsity. With powers precomputed, $O(P_0)$ bits per table or sampler operand suffice, including indices. The optimizer weight total grows by a factor at most $2M^2Q^4$ each step. The sum of the bit lengths of all stage denominators is $O(N^2u)$, and gain tests use integer powers of degree $O(p^2)$. One sufficient upper bound on work and space outside the oracle and scale certification is therefore
$$
\begin{aligned}
 O\Big(&P_0^2[M^2(n+1)S^2a^2+N(M^2+S^2+n(a^2+M+I+R))]\\
      &+NZ^2[M^2+M\ell(MQ^2)\ell(p)]\Big)\ \text{bit operations},\\
 O\Big(&P_0[M^2(n+1)S^2+I]+MZ\Big)\ \text{bits}.
\end{aligned}
$$
Storing the entire tape adds $HBR$ bits. Probes, preprocessing and arithmetic are separate from the bare bit count. A stream can discard unused bits. The displayed estimates charge worst-case retry counts.

For fixed $\gamma>0$ let $x=\lceil e^{n\gamma}\rceil$, $l=\lceil n\gamma\rceil$, and use subscripts for substitution of the corresponding label counts. The positive scale $b$ can vary with the cell. The bounds hold eventually on the linear grid.

| Quantity | General $M$ | Exponential | Linear |
| --- | --- | --- | --- |
| Exact [X2](../manuscripts/fourier.md) formula | One parameterized one-letter integral, two $M$-dimensional Euclidean integrals, $O(M)$ summands | $O(x)$ summands, dimensions $x$ | $O(l)$ summands, dimensions $l$ |
| Optimization | $M$ simplex variables, $M+1$ constraints, two extra scalar parameters in X2 | $x,x+1$ and two scalars | $l,l+1$ and two scalars |
| $K$ | $\Theta(Ln^2M^2)$ | $\Theta(Ln^2x^2)$ | $\Theta(Ln^4)$ |
| $d$ | $O(n^2M^3(b+\log M))$ | $O(n^2x^3(b+n\gamma))$ | $O(n^5(b+\log n))$ |
| $s+1$ | $O(I+n(b+\log M)+\log(2n))$ | $O(I_x+n(b+n\gamma))$ | $O(I_l+n(b+\log n))$ |
| $N$ | $\Theta(M^{11}+Ln^2M^8)$ | $\Theta(x^{11}+Ln^2x^8)$ | $\Theta(n^{11}+Ln^{10})$ |
| $R$ | $O(1+\log(LnM))$ | $O(n+\log L)$ | $O(1+\log(Ln))$ |
| One-letter prefix calls | $O(M^2a^2+NnI)$ | $O(x^2a_x^2+N_x nI_x)$ | $O(l^2a_l^2+N_l nI_l)$ |
| Fair bit cap | $HBR$ | $H_x B_x R_x$ | $H_l B_l R_l$ |
| Time and memory outside oracle | Polynomial in $n,M,b,L$ | $\exp(O(n\gamma))$ times a polynomial in $n,b,L$ | Polynomial in $n,b,L$ |

The statistical tests use the specified precision even when error vanishes. The numerical computation grows with $n$ at fixed $M$. For $n=1,M=2,b=0,L=1$ its nominal tape cap already exceeds $2.3\cdot10^{19}$ bits. This upper bound yields no lower bound on actual consumption. The conditional polynomial estimate does not settle unrestricted deterministic evaluation, scale certification or a uniform implementation on arbitrary measurable inputs. It supplies no impossibility theorem for other methods.

## Primary comparisons

* [Vákár and Ong, §10, Lemmas 5 and 6, p. 29](https://arxiv.org/pdf/1810.01837v2#page=29) describe uniform realization of a probability kernel and extension to subprobabilities by an extra outcome. A16-J and the flag in A16-O specialize these facts to finite laws. Standard Borel structure is needed only for the realized spaces in that reference, and the finite outputs here meet it regardless of the original observation space.
* [Ramsey and Pfeffer, §3.3, equations (1) and (2), p. 156](https://www.cs.tufts.edu/~nr/pubs/pmonad.pdf#page=3) give the point and iterated expectation identities for probability measures. The closure used here is their finite sum calculation with arbitrary nonnegative outer and inner weights.
* [Saad, Freer, Rinard and Mansinghka, §4, Algorithm 3, lines 1–5](https://arxiv.org/pdf/2003.03830#page=5) use dyadic rejection and a strict cumulative lookup. The cap and exact probability on every completed tape require the additional finite count in A16-T.
* [Bagnall, Stewart and Banerjee, Lemma 3.6 and Theorems 3.8–3.9](https://arxiv.org/pdf/2211.06747#page=10) give a uniform tree law and preservation of expectations when replacing biased choices by fair ones. [Their §1.3](https://arxiv.org/pdf/2211.06747#page=5) specifies the scope of resource guarantees. T25 uses finite capped calls, explicit flag mass, signed terminal tests and a worst-case bit budget.
* [Howard, Ramdas, McAuliffe and Sekhon, Appendix A.1, equation (46) and the paragraph following](https://arxiv.org/pdf/1810.08240#page=26) sum a budget over epochs and then restrict to a tail. The double telescoping argument here is a direct union bound. The application to this ordered-pair sampler, its adaptive optimizer and both rate grids is specific to the project. These comparisons establish no priority claim.

## Independent exact diagnostics

Run the block from the repository root with Python 3. The first part uses all endpoints of the common interval partition in a $5$ by $7$ rectangle with $L=3$. It tests zero weights and disjoint versus nested bad intervals and prints the number of cells, partition intervals and failure mass. The next part enumerates all padded tapes of a branching tree at caps zero through two. It checks a signed payoff, early leaves, dummy branches, zero-width draws and a deliberately undersized width. It prints the cap, largest charge and counts for values $0,3,4,\bot$. At cap two the conditional probability of zero is $2080/(4096-376)=52/93$ versus ideal $5/9$.

The third part uses synthetic integer rows for the generic `realize_run`, with $M=3$, $n=N=R=2$, $d=s=J=1$, $B=31$, $H=12$. Each ordered pair has a table of 27 slots scaled by $D=56$. One off-diagonal pair vanishes. Direct product masses are evaluated in units of $1/(2W)$ and multiplied by the six local retentions. Independently, the integer recursion counts blocks by adding one trial at the front, retaining all padding. It checks every decoded vector mass and the two-step terminal event with the actual rounded gain update and score correction. The count includes rejection at either iteration. This compresses $2^{744}$ equally likely tapes by integer multiplicities. The synthetic rows test the algebra, **without** the T19 accuracy budget. The event $z\ge1/3$ is an arbitrary diagnostic test, independent of `good`. Output gives the pooled numerator, positive paths, decoded vectors, optional numeric outcomes and tape length, then the rejection and test probabilities as numerator and denominator exponent in base two. The final two lines use the actual parameter formulas for $(n,M,b,L)=(1,2,0,1),(3,7,11,9)$ and print $K,d,s,N,H,B,R,HBR$.

```sh
python3 - <<'PY'
from itertools import product, accumulate, pairwise
from fractions import Fraction as F
from collections import Counter
from bisect import bisect_right
from math import prod

# One common uniform source, all endpoints included as left endpoints.
rates = [F(1,3*n*(n+1)*m*(m+1)) for n,m in product(range(1,6),range(2,9))]
for nested in [False,True]:
    start = [0]*len(rates) if nested else list(accumulate(rates,initial=0))[:-1]
    laws = [(a,0,q,0,1-a-q) for a,q in zip(start,rates)]
    ends = [list(accumulate(w)) for w in laws]
    intervals = list(pairwise(sorted({0}.union(*ends))))
    atoms = [(b-a,[bisect_right(e,a) for e in ends]) for a,b in intervals]
    for h,w in enumerate(laws):
        assert tuple(sum(t for t,r in atoms if r[h]==i) for i in range(5))==w
    fail = sum(t for t,r in atoms if 2 in r)
    assert fail==(max(rates) if nested else sum(rates)) <= F(1,6)
    print(len(laws),len(atoms),fail)

# Node format is width, weights, children. Leaves are integers.
tree = (2,[1,0,1,1],[0,99,(2,[1,0,2],[(0,[1],[3]),99,0]),
                       (1,[1,1],[4,(2,[0,2,1],[99,4,3])])])
def execute(t, tape, B, R):
    used=0
    while isinstance(t,tuple):
        b,w,child=t
        block,tape=tape[:R],tape[R:]
        for trial in block:
            u=trial>>(B-b)
            used+=b
            if u<sum(w):
                t=child[bisect_right(list(accumulate(w)),u)]
                break
        else:
            return None,used
    return t,used

def law(t,R):
    if isinstance(t,int):
        return Counter({t:F(1)})
    b,w,child=t
    a=1-F(2**b-sum(w),2**b)**R
    z=Counter()
    for v,c in zip(w,child):
        for y,p in law(c,R).items():
            z[y]+=a*v*p/sum(w)
    return +z

for R in [0,1,2]:
    rows = [execute(tree,t,2,R) for t in product(range(4),repeat=3*R)]
    hist = Counter(y for y,k in rows)
    mx = max(k for y,k in rows)
    assert len(rows)==2**(6*R) and mx<=6*R and not hist[99]
    mass=law(tree,R)
    assert hist[None]==len(rows)*(1-sum(mass.values()))
    assert all(hist[y]==len(rows)*p for y,p in mass.items())
    signed={0:5,3:-7,4:8,None:-2}
    assert sum(signed[y] for y,k in rows)==len(rows)*(
        -2+sum((signed[y]+2)*p for y,p in mass.items()))
    print(R,mx,[hist[y] for y in (0,3,4,None)])
assert F(hist[0],len(rows)-hist[None])!=F(5,9)
assert execute((0,[1],[4]),[0],0,1)==(4,0)
assert execute((0,[1,1],[0,1]),[0],0,1)==(0,0)

# A small instance of Rows and realize_run, with n=N=R=2.
M,Q,D,B,R=3,440*3**3,56,31,2
V=2**(B*R)
slots=list(product(range(3),repeat=M))
pairs=list(product(range(M),repeat=2))
inc=list(product(range(2),repeat=2))
def row(w):
    # Integer block counts, computed in reverse trial order.
    T=sum(w.values())
    assert T>0 and min(w.values())>=0
    b=(T-1).bit_length()
    assert b<=B
    U=2**(B-b)
    reject=2**B-T*U
    count=Counter()
    for j in range(R):
        for i,v in w.items():
            count[i]=v*U*2**(B*j)+reject*count[i]
    assert sum(count.values())+reject**R==V
    return +count

def retain(t):
    return 1-(1-F(t,2**(t-1).bit_length()))**R

def group(p,x):
    return tuple(x[i]-1 for i in p)

def vec(x,y):
    return tuple((0,6,3)[i]*(0,6,3)[j] for i,j in zip(x,y))

def add(a,b):
    return tuple(i+j for i,j in zip(a,b))

paths,by,groups,tops,rows=Counter(),Counter(),{},{},{}
for p in pairs:
    i,j=p
    w=Counter({(1,1,2):1+i,(1,1,0):3+j,(2,1,2):5,(2,2,1):7,(1,2,2):9})
    if p==(0,2):
        w.clear()
    w[0,0,0]=D-sum(w.values())
    rows[p]=w
    g=groups[p]=Counter()
    for x in slots:
        k=group(p,x)
        if min(k)>=0:
            g[k]+=w[x]
    top=tops[p]=Counter()
    for k,l in product(inc,repeat=2):
        a=add(k,l)
        top[a]+=g[k]*g[l]*9*2**(2-max(a))
    if i==j:
        continue
    for x,y in product(slots,repeat=2):
        z=vec(x,y)
        u=w[x]*w[y]*min(z[i],z[j])
        if u:
            paths[p,x,y]=u
            by[p]+=u
    assert by[p]==sum(top.values())

# Direct product weights with a retention at each positive choice.
T=sum(by.values())
flat=Counter()
for (p,x,y),u in paths.items():
    k,l=group(p,x),group(p,y)
    g=groups[p]
    a=add(k,l)
    t=tops[p][a]//(9*2**(2-max(a)))
    totals=(T,by[p],t,g[k],g[l],g[l])
    flat[vec(x,y)]+=F(u,T)*prod(map(retain,totals))

# Recursive block counts for the pair, state and two backward steps.
draw=Counter()
for p,v in row({p:by[p] for p in pairs}).items():
    g=groups[p]
    def letters(k):
        return row({x:rows[p][x] if group(p,x)==k else 0 for x in slots})
    for a,f in row(tops[p]).items():
        pred={k:tuple(i-j for i,j in zip(a,k)) for k in inc}
        for k,h in row({k:g[k]*g[pred[k]] for k in inc}).items():
            l=pred[k]
            j=row({r:g[r] if r==l else 0 for r in inc})[l]
            for (x,c),(y,d) in product(letters(k).items(),letters(l).items()):
                draw[vec(x,y)]+=v*f*h*c*j*d
assert {z:F(t,V**6) for z,t in draw.items()}==flat

def advance(a,z):
    m=sum(min(z[i],z[j]) for i,j in pairs if i<j)
    x=[(3*(Q-1)*v+sum(a))*u for v,u in zip(a,z)]
    S=sum(t**5 for t in x)
    ticks=[]
    for t,u in zip(x,z):
        A=Q*u
        left,right=0,A//m+1
        while left+1<right:
            k=(left+right)//2
            if A**5*t**20 <= (A-k*m)**5*S**4:
                left=k
            else:
                right=k
        ticks.append(left)
    b=[3*(Q-1)*k+sum(ticks) for k in ticks]
    y=F(sum(i*j for i,j in zip(a,b)),sum(a)*3*Q**2)
    return [v*(9*Q**4+h) for v,h in zip(a,b)],y

def score(y):
    return F(T,8*D**2)*max(0,y/2-F(44,Q))
hist=Counter()
one=sum(draw.values())
for z,v in draw.items():
    a,y=advance([1]*3,z)
    for u,j in draw.items():
        hist[score(y+advance(a,u)[1])]+=v*j
hist[None]=(V**6-one)*(V**6+one)
assert sum(hist.values())==V**12
ok=sum(v for u,v in hist.items() if u is not None and u>=F(1,3))
assert F(V**12-ok,V**12)==1-sum(
    t*r for z,t in flat.items() for a,y in [advance([1]*3,z)]
    for u,r in flat.items() if score(y+advance(a,u)[1])>=F(1,3))
print(T,len(paths),len(flat),len(hist),12*B*R)
for c in (hist[None],ok):
    x=F(c,V**12)
    print(x.numerator, x.denominator.bit_length()-1)

# Actual T19/T22/T26 budgets independent of any grid diagnostic.
for n,M,b,L in [(1,2,0,1),(3,7,11,9)]:
    ell=int.bit_length
    K=2*L*n*(n+1)*M*(M+1)
    Q=440*M**3
    J=n*Q
    g=ell(Q)+(n+2)*ell(M)+b*n
    d=J*g
    s=ell(6*n)+M*ell(d+2)+g
    B=1+n*(s+2+M*ell(d+2))+n*d*ell(J+1)+(n+2)*ell(M)
    N=M**2*Q**3+2*K*Q**2
    H=N*(2*n+2)
    R=ell(K*H)
    assert F(2*Q**2,N)+F(H,2**R)<=F(2,K)
    print(K,d,s,N,H,B,R,H*B*R)
PY
```

Python 3.14.10, exit 0.

```text
35 36 35/324
35 29 1/36
0 0 [0, 0, 0, 1]
1 5 [24, 6, 12, 22]
2 9 [2080, 600, 1040, 376]
37449 98 14 76 744
19059655843373972126806977342401550922446901297996939970983 194
40010838495523436825262481443496863899424421019699421585 188
24 63360 53 175051571200 700206284800 760414 44 23427653121395916800
12096 29882160 246 168987618743820800 1351900949950566400 1703284405 74 170397713581505909982737408000
```

## Formal verification scope

Each link identifies the source of the exact type, including the definitions wrapped by the joint declarations. Use the [pinned environment](../ENVIRONMENT.md), Lean 4.37.0-rc1, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and command `bash scripts/verify.sh theorem Statement.X MinimaxTesting.Y` for the indicated module and declaration. For all rows A16 is the independent mathematical reviewer. No Lean job was run for this record. Transitive axiom lists, both kernel results, logs, exit statuses and clean repeats remain pending with the coordinator. Individual component checks are possible with the same command. The last row is the intended combined target.

| Claim | Exact Lean type | Revision | X | Y |
| --- | --- | --- | --- | --- |
| A16-J | [Marginal realization](../../Statement/AllCellsCoupling.lean#L75-L77) | `790d112` | AllCellsCoupling | AllCells.realize |
| A16-J | [Coupling](../../Statement/AllCellsCouplingTests.lean#L20-L40) | `790d112` | AllCellsCouplingTests | AllCells.coupling |
| A16-O | [Finite composition](../../Statement/OutputLaw.lean#L52-L54) | `56cf207` | OutputLaw | Cap.Discrete.bind |
| A16-O | [Backward finite sum](../../Statement/OutputDraw.lean#L14-L15) | `56cf207` | OutputDraw | Cap.discrete_back |
| A16-O | [Endpoint finite sum](../../Statement/OutputDraw.lean#L35-L36) | `56cf207` | OutputDraw | Cap.discrete_word |
| A16-O | [Proposal finite sum](../../Statement/OutputDraw.lean#L40-L42) | `56cf207` | OutputDraw | Cap.discrete_draw |
| A16-O | [Terminal functional](../../Statement/OutputRun.lean#L11-L22) | `56cf207` | OutputRun | Cap.terminal_discrete |
| A16-O | [Indicator identity](../../Statement/OutputRun.lean#L28-L30) | `56cf207` | OutputRun | Cap.terminal_event |
| A16-O | [Subprobability](../../Statement/OutputRun.lean#L40-L43) | `56cf207` | OutputRun | Cap.terminal_bound |
| A16-O | [Completion](../../Statement/OutputReport.lean#L16-L20) | `56cf207` | OutputReport | Cap.report |
| A16-O | [Defect](../../Statement/OutputReport.lean#L47-L49) | `56cf207` | OutputReport | Cap.report_bad |
| A16-O | [Validity transfer](../../Statement/OutputReport.lean#L56-L62) | `56cf207` | OutputReport | Cap.report_valid |
| A16-O | [Zero case](../../Statement/OutputCell.lean#L16-L18) | `56cf207` | OutputCell | Cap.silent |
| A16-O | [Positive cell](../../Statement/OutputCell.lean#L23-L49) | `56cf207` | OutputCell | Cap.cell |
| A16-T | [Block padding](../../Statement/TapesRow.lean#L38-L39) | `a293365` | TapesRow | Tapes.cut_mean |
| A16-T | [One-node law](../../Statement/TapesRow.lean#L83-L85) | `a293365` | TapesRow | Tapes.row_mean |
| A16-T | [Full tape guarantees](../../Statement/Tapes.lean#L132-L156) | `a293365` | Tapes | Tapes.guarantees |
| A16-E | [One row](../../Statement/BitRealization.lean#L13-L20) | `a8247ce` | BitRealization | Cap.realize_row |
| A16-E | [Backward tree](../../Statement/BitBack.lean#L18-L22) | `a8247ce` | BitBack | Cap.realize_back |
| A16-E | [Endpoint and word](../../Statement/BitBack.lean#L42-L49) | `a8247ce` | BitBack | Cap.realize_word |
| A16-E | [One draw](../../Statement/BitRun.lean#L13-L19) | `93489e9` | BitRun | Cap.realize_draw |
| A16-E | [Full run](../../Statement/BitRun.lean#L41-L48) | `93489e9` | BitRun | Cap.realize_run |
| A16-E | [Reindexed fair law](../../Statement/BitCell.lean#L23-L25) | `5ccc5b0` | BitCell | Cap.tape_reports |
| A16-E | [Positive cell with tapes](../../Statement/BitCell.lean#L37-L69) | `5ccc5b0` | BitCell | Cap.bit_cell |
| A16-J,O,T,E | [Joint declaration](../../Statement/Computation.lean#L19-L98) | `4639118` | Computation | computation |

## Outcome and handover

The coordinator can replay `bash scripts/verify.sh theorem Statement.Computation MinimaxTesting.computation` at `4639118`. A16-C, the numerical checks and the explicit experiment-array instantiation above are outside that exported type. A separate implementation proof should prescribe ordered prefix access, charge the construction and traversal of each row, and expose an executable state transition with its resource bounds. [T27](T27_coord_17.md) should be reviewed separately for the stronger fixed-experiment score statement. The new [T28](T28_interval_01.md) and [T29](T29_table_01.md) assignments address prefix access and table construction. The remaining unrestricted access, zero detection, deterministic evaluation and validation questions stay open on the [board](../BOARD.md#research-avenues).
