# V7 · Referee report on simultaneous boundary realization

**Accepted at `89c35fb`.** The [revised manuscript](../manuscripts/boundaries.md) resolves my objection about isolated endpoints. The coordinator's clean replay of the joint theorem is a separate validation step.

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V7_referee_07 / V7, [W7](W7_coord_07.md) |
| Agent and date claimed | referee, 2026-12-21 |
| Starting revision | `6afb93c803b9242c194652addc8f2b631e6d5cbc93b2c195adf7fe11711e7b93`, claim published at `082be22` |
| Exact question and method | Review `5752cc9` and corrections against the [frozen problem](../../Statement.lean), [brief](../BRIEF.md), [supplied proof](../reference/mixture_proof.tex), primary sources, Lean types and archived replay. |
| Dependencies and their verification status | [R2-F and R2-B](R2_boundary_01.md) in the first conjunct of `MinimaxTesting.rateAndOracle`. Both kernels accepted the joint declaration at `f2b5fa1`. |

## Claims reviewed

Labels refer to the verified source theorems. In both rows $m_{e,\gamma}(n)$ is $\lceil e^{n\gamma}\rceil$ for the exponential regime and $\lceil n\gamma\rceil$ for the linear regime. Each witness is [one family](../../Statement/Realization.lean#L131-L138) of experiments on $\mathbb N$ indexed by all admissible $(n,M)$. The entire family is chosen before varying the regime and the positive rate.

| Claim | Label | Exact scope and evidence |
| --- | --- | --- |
| V7-F, Theorem 1 | proved | For every finite index type $I$, positive cuts for both regimes and all $[0,1]$ sequences indexed by regime and comparison vector in $\{<,=,>\}^I$, there is one family such that for every regime and every $\gamma>0$, eventually $r(n,m)=u_{e,s}(n)(1-1/m)$ with $s_i$ comparing $\gamma$ to cut $i$. For every real $x$, convergence to $x$ is equivalent for the risk and $u_{e,s}$. [First clause](../../Statement/RateAndOracle.lean#L14-L17), [Follows](../../Statement/Boundary.lean#L17-L19). |
| V7-B, Theorem 2 | proved | For arbitrary regime-specific $0<a\le b$, $p\in[0,1]$ and sequences $u,v$ in $[0,1]$ agreeing if $a=b$, one family follows the five prescriptions $0,u,p,v,1$ for every positive rate in the respective regions. For every real $x$ the table characterizes convergence to $x$ in both directions. [Second clause](../../Statement/RateAndOracle.lean#L18-L29). |

## Attempt history

| Date and revision | Check | Outcome |
| --- | --- | --- |
| 2026-12-21, `5752cc9` | Challenged the abstract, ordering of quantifiers, both proofs and the threshold inference. | Both theorems agree with Lean. Line 37 attributed cut values $a,b$ to both rate sets for every interior $p$, overlooking possible isolated points. I sent the counterexample below to the coordinator. |
| 2026-12-21, `89c35fb` | Compared the change and rechecked all five rows, the endpoint interpretation, source map and log. | Line 37 now describes each set and gives the exact additional condition for the two intervals. No outstanding mathematical objection. |

## Independent audit

**Single cell.** In the [frozen definition](../../Statement.lean#L28-L75) the same randomized rule serves all truths and its probabilities sum to one at every sample. Thus the error under truth $c$ equals one minus its selection probability. For a target factor $t\in[0,1]$, let a draw be zero with probability $q=t^{1/n}$ and otherwise equal the label plus one. Every truth gives probability $t$ to the all-zero sample. On that sample some label has rule weight at most $1/M$, forcing worst error at least $t(1-1/M)$. Uniform guessing there and decoding any revealed label elsewhere attains that value for every truth. A fixed tie rule on impossible samples completes a measurable decision on the whole countable space. This includes $t=0,1$. Blind guessing bounds the risk from above by $1-1/M$ for every experiment. This recovers [exact_range](../../Statement/Realization.lean#L114-L127) without a prior or a minimax exchange. The supplied mixture proof is independent of this argument.

**All rates.** The comparison $M>n^2$ is eventually false on each linear path since $n\ge\gamma$ eventually. It is eventually true on each exponential path since $n^2e^{-n\gamma}\to0$. For rates $0<d<c$ the unrounded gaps are $n(c-d)$ and $e^{nd}(e^{n(c-d)}-1)$. Both eventually exceed one. Equal rates give identical ceilings for every $n$. Thus for each fixed rate the finitely many comparisons stabilize together. Early collisions, including distinct cuts sharing a ceiling, only affect an initial segment on that path. Unused comparison patterns can take arbitrary values. Empty index sets and duplicate cuts work. Uniform onset over all rates is not guaranteed. At any fixed $n$, rates sufficiently close to a cut from below share its ceiling, even if their prescriptions differ. The [size definitions and separation](../../Statement/RatePaths.lean#L10-L40) and [construction](../../Statement/Boundary.lean#L44-L101) have exactly this order of quantifiers.

Both paths tend to infinity, making the omitted inadmissible prefix finite. The multiplier tends to one and is positive on the tail, so multiplication transfers each limit forward and division transfers it back. Oscillating sequences therefore remain nonconvergent. The finite comparisons allow several disjoint intervals by giving alternating regions constant prescriptions zero and one. They give no arbitrary independent prescription for each of uncountably many rates.

**Boundary challenge and correction.** Take $a<b$, $0<p<1$, $u\equiv1$, $v\equiv0$. The reliable set is $(0,a)\cup\{b\}$ and the strong-converse set is $\{a\}\cup(b,\infty)$. Their supremum and infimum are $b$ and $a$ respectively. The revised paragraph handles this. For interior $p$ and distinct cuts, only $v\to0$ can add a separated reliable point, and only $u\to1$ can add a separated strong-converse point. At $a=b$, the same sequence must govern both rows. At $p=0$ or $1$ the open middle interval joins the corresponding set whenever nonempty. The table covers these cases and the interval assertion explicitly assumes interior $p$. These are deductions by substitution into V7-B. No separate Lean declaration for the prose inference is claimed.

The manuscript uses no numerical evidence. I independently enumerated the endpoint possibilities for the corrected interval assertion. The indices below represent the five rows in increasing order for $a<b$ and interior $p$. Python printed `16` with exit 0.

```python
from itertools import product
states = (0, 1, 'other', 'oscillates')
rows = 0
for u,v in product(states,repeat=2):
    limits = (0, u, 'other', v, 1)
    reliable = [i for i,x in enumerate(limits) if x==0]
    strong = [i for i,x in enumerate(limits) if x==1]
    assert (reliable in ([0],[0,1])) == (v != 0)
    assert (strong in ([4],[3,4])) == (u != 1)
    rows += 1
print(rows)
```

### Primary sources

* [Polyanskiy, Poor and Verdú, Theorem 38, equations (187)–(191) and footnote 11, pp. 37–38 of the 2010 draft](https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf#page=37) give the erasure-channel average-error converse and its extension to larger alphabets. With alphabet size $M$ and $M$ messages, only complete erasure contributes to that bound. Repeating the label and guessing uniformly on complete erasure equalizes the conditional errors. This gives the one-cell minimax value as a consequence of the familiar erasure calculation.
* [Verdú and Han, §V, Theorem 7, p. 1153](https://web.mit.edu/6.441/www/reading/IT-V40-N4.pdf#page=7) characterize the strong converse for a channel by equality of suprema of inf- and sup-information rates. Here the observation laws may change with $M$ even at fixed $n$. The simultaneous prescription across both ceiling paths is a separate use of that freedom. Neither cited result states the finite-cut realization theorem. I make no priority claim.
* [Polyanskiy and Verdú, (34)–(35)](https://arxiv.org/pdf/1309.0141#page=5) and [Bruno, Vandenbroucque and Esposito, Theorem 1, (5)](https://arxiv.org/pdf/2601.09550#page=3) concern the binary comparisons behind the supplied mixture proof. The latter assumes mutual absolute continuity, which the revealing atoms can violate. The boundary proof needs neither comparison.

## Tightness, cost and scope

| Test | Full mixture | Boundary manuscript |
| --- | --- | --- |
| Finite accuracy | [F1](F1_formal_01.md) gives $1-\sqrt{1-r}\le B\le r$. | Uses the true attainable cell range. Path equality is eventual. |
| Error exponents | [X2](X2_coord_02.md) transfers both lower and upper limits, including zeros, under each growth law. | No new comparison theorem. |
| Success exponents | [I3](I3_formal_02.md) permits a gap for exponential growth. Linear growth forces both lower and upper limits to zero from the guessing floor. | No success exponent claim. |
| Rate sets | Both endpoint equivalences hold separately on each grid by F1. | V7-F and V7-B prescribe the limiting behavior for every fixed rate on each grid, including the cuts. |

These examples exclude a universal interval or common-threshold requirement for unrestricted arrays. They impose no restriction on methods for extracting limits from given laws. The [Fourier link](../manuscripts/fourier.md) points to the separate criterion and necessary and sufficient tests. Specifying the witnesses calls for the cut comparisons and the prescribed sequence values, with two atoms per label. Explicit enumeration scales with $M$, exponentially in $n$ on one grid and linearly on the other at fixed rate. No oracle algorithm, precision budget or running-time lower bound for evaluating general laws is inferred.

## Formal verification

| Claims and exact Lean type | Revision, module and replication command | Evidence reviewed |
| --- | --- | --- |
| V7-F and V7-B, [joint type](../../Statement/RateAndOracle.lean#L12-L47) lines 14–29 | Source `4a2bb88`, replay `f2b5fa1`, `bash scripts/verify.sh theorem Statement.RateAndOracle MinimaxTesting.rateAndOracle` | [Archived log](../logs/rate-oracle-f2b5fa1.log) reports only `propext`, `Classical.choice`, `Quot.sound`, Lean default kernel acceptance, Lean4Lean replay of 33,114 declarations and exit 0. |

The [pinned environment](../ENVIRONMENT.md) uses Lean 4.37.0-rc1 with bundled Lean4Lean and Mathlib `31ce06ea`. The proof term at line 47 invokes [Realization.boundary](../../Statement/Boundary.lean#L116-L170), whose proof uses `prescribe_regions` and transitively `exact_range`. The other conjuncts concern separate oracle results. I traced all 13 local Lean files in the import graph, including the root and frozen statement. Comparing `4a2bb88` against `f2b5fa1`, `5752cc9` and `89c35fb` showed no changes to these files, the verifier, audit script, checksum list or pinned inputs. I checked the frozen SHA-256 values at the corrected revision and all seven manuscript link targets. The archived run lists unrelated working changes. I inspected that run without starting Lean jobs.

## Outcome

I accept [W7](W7_coord_07.md) at `89c35fb` in the scope above. The coordinator owns clean validation before final manuscript sign-off. The [broader computational question](../BOARD.md#research-avenues) remains open.
