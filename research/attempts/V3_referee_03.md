# Fresh referee report on equal mixture tables

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | V3_referee_03, V3 for W3 |
| Agent and date claimed | gap_referee, 2026-12-21 |
| Starting revision | `da825b0`, manuscript at `d3c1dae`, verification source at `722fa9d` |
| Exact question and method | Independently reconstruct and challenge I3-F,R,O,L in [mixture-gap.md](../manuscripts/mixture-gap.md). Check scope against the frozen formulation, declarations and primary sources. |
| Dependencies and their verification status | [I3](I3_formal_02.md) reported proved on the board. The coordinator handles clean replay separately. |

## Claims

The labels below refer to the existing [I3 claims](I3_formal_02.md#claims). This review adds no theorem. Write $S=1-e_n^\star$, $U=1-B$ and $k=\lceil\sqrt M\rceil$.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I3-F | At each $n\ge1,M\ge2$ there are two experiments on $\mathbb N$ with $U_A=U_D=S_D=1/k$ and $1/M\le S_A\le2/M$. | proved | Theorem 1, finite part | F1, Realization |
| I3-R | One fixed pair of arrays realizes these cells. For all $\gamma>0$ the exponents of $(S_A,S_D,U_A,U_D)$ are $(\gamma,\gamma/2,\gamma/2,\gamma/2)$ under exponential growth and all zero under linear growth. | proved | Theorem 1, paths | I3-F |
| I3-O | For each $\gamma>0$ every map of the entire scalar table to an extended nonnegative rate or a real sequence fails on some array with a finite true exponential-path success exponent. Matching a sequence requires eventual positivity and the correct scaled logarithmic limit. | proved | Theorem 2 | I3-R |
| I3-L | Whenever $\log M_n/n\to0$, every eventually valid $0\le v_n\le e_n^\star$ has $-\log(1-v_n)/n\to0$ for arbitrary row experiments. | proved | Theorem 3 | Uniform guessing |

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `da825b0` | Submitted claim to coordinator | Published at `c522afa` | Review pending | No verdict yet |
| 2026-12-21, `d3c1dae` | Reconstructed all three proofs and checked declarations at `722fa9d` | Requested explicit nonnegativity in the abstract and an extension of D's rule to impossible samples | Without a sign requirement the expression $v_n=1-\exp(n)$ is below every error but yields scaled rate $-1$. | Theorem 3 already has the needed assumption. All three theorem statements passed. |
| 2026-12-21, `7621da7` | Rechecked the entire manuscript, particularly lines 5 and 33 | Accepted | Both issues resolved | Proof sources unchanged |

## Independent audit

**Finite witnesses.** I checked $M=2$, an incomplete last block, square $M$ and general $M$. In each case $2\le k\le M\le k^2$, so the first block has $k$ members. A mixture concentrated at a single one of them is allowed by [the closed simplex](../../Statement.lean#L44-L49). At powers $p>1$, the identical laws give a forward sum at least $k(1-a)^p$. The other maxima are nonnegative even under singularity. The limit as $p\downarrow1$ works also at $a=1$. The admissible set contains 1, so taking its infimum yields $U\le1/k$ without presuming an optimizer in either order or tolerance.

For A, group $g$ is disclosed with probability $1-q^n=1/k$ under each label in that group. If $W_g$ is its mixture weight, each member's binary acceptance event therefore costs $W_g/k$ under the common mixture. For each order, forward Hölder on the event and reverse Hölder on its complement bound the contributions by this cost. An infinite forward divergence contributes zero and an infinite reverse divergence contributes $-\infty$ since $1-1/k>0$. This also covers $W_g=0$ and $W_g=1$. Summing the per-label suprema costs at most $\sum_g W_g=1$. The binary events can overlap because [the operative inequality](../../Statement/FormalHolder.lean#L98-L115) accepts any one binary coordinate at a time. This proves feasibility, without using overlapping events as a multiclass rule.

Independently, average the diagonal success of any common rule over labels. On the blank atom its numerator is $1-1/k$, by normalization. Each occupied block adds at most $1/k$ off that atom. Dividing by $M$ upper bounds the worst-label success by $2/M$. Uniform guessing gives the other inequality. D admits the first-observation rule in the revision. Its normalized extension is measurable on the countable sample space. The formal proof [lifts a zero-risk group decoder](../../Statement/Gap.lean#L16-L76), which gives the same lower bound. F1 then gives $1/k\le S_D\le U_D\le1/k$.

**Paths and forecasts.** The logarithmic error in using $\log M$ for $-\log S_A$, or $\frac12\log M$ for $\log k$, is at most $\log2$. Ceiling a real $x\ge1$ multiplies it by at most two. These facts give both path limits, with only an inadmissible initial segment on the linear path. [Family](../../Statement/Realization.lean#L131-L135) fixes every cell before the choice of $\gamma$. Both tables use zero at invalid cells. Equality on the entire domain forces an arbitrary deterministic function to return one answer. A nonpositive forecast infinitely often already fails the [definition of exponent](../../Statement/GapRates.lean#L63-L73). Otherwise the scaled sequence cannot converge to both distinct finite rates. On an arbitrary subexponential path, [valid](../../Statement/GapRecovery.lean#L51-L59) permits different spaces in each row. Uniform guessing bounds the scaled logarithm between $0$ and $\log M_n/n$ eventually.

**Sources.** [Polyanskiy and Verdú, equations (34)–(35)](https://arxiv.org/pdf/1309.0141#page=5) compare decisions with binary tests under one auxiliary law and average the costs. [Bruno, Vandenbroucque and Esposito, Theorem 1, equation (5)](https://arxiv.org/pdf/2601.09550#page=3) give the two Rényi directions under mutual absolute continuity. The latter hypothesis can fail here, so the directional Hölder argument from [F1](../manuscripts/mixture.md#proof) matters. I also checked the apparent counterpoint of [Vazquez-Vilar et al., Theorem 1, equations (13)–(15)](https://arxiv.org/pdf/1411.3292#page=4). Their exact Bayesian characterization uses a joint binary test and an optimized auxiliary distribution. Its input is richer than the scalar table here. These sources supply background and do not establish the matching arrays. The forecasting obstruction follows directly from equality of the tables. I make no priority claim.

## Tightness and cost

| Test | Full mixture and true risk on these arrays | Scope |
| --- | --- | --- |
| Finite accuracy | F1 applies to both arrays. | No failure of finite accuracy |
| Error exponent | Both lower and upper limits are zero for both arrays and both growth laws as the errors tend to one. | No obstruction here |
| Success exponent | I3-R gives actual limits, hence coincident lower and upper limits for each sequence. | I3-O excludes universal scalar recovery under exponential growth. I3-L covers every linear rate. |
| Endpoint rates | For both arrays and growth laws, every positive rate gives error tending to one and none gives error tending to zero. There is no boundary in the positive domain. | No obstruction here |

The forecast receives the exact infinite table for free. Precision, memory and work are unbounded in both growth regimes. No algorithm, numerical result, evaluation complexity or computational lower bound is claimed. The [witness cost discussion](I3_formal_02.md#tightness-and-cost) is separate.

## Impossibility and recovery

The two witnesses differ in the chance of disclosing a group despite identical scalar values. Any universal method preserving exponential success exponents needs information distinguishing these arrays. On this pair, knowing whether disclosure is certain suffices to recover the success exponent. General recovery from richer summaries remains a separate [research avenue](../BOARD.md#research-avenues).

## Formal verification

I checked the following exact types under `MinimaxTesting.Gap` at `722fa9d`. The source comparison with `0110369` found no frozen changes. The cited Gap, Formal and Realization files were unchanged through `7621da7`.

| Claim | Module and exact declaration |
| --- | --- |
| I3-F | [Statement.Gap.matched and Matched](../../Statement/Gap.lean#L78-L88) |
| I3-R | [Statement.GapRates.path_limits](../../Statement/GapRates.lean#L75-L79) and [sharp_gap](../../Statement/GapRates.lean#L126-L132) |
| I3-O | [Statement.GapRecovery.scalar_obstruction](../../Statement/GapRecovery.lean#L27-L28) |
| I3-O | [Statement.GapRecovery.sequence_obstruction](../../Statement/GapRecovery.lean#L39-L40) |
| I3-L | [Statement.GapRecovery.subexponential_success](../../Statement/GapRecovery.lean#L56-L59) |
| I3-L | [Statement.GapRecovery.linear_success](../../Statement/GapRecovery.lean#L77-L79) |
| Joint | [Statement.GapRecovery.recovery](../../Statement/GapRecovery.lean#L84-L101) |

The [recorded replay](../logs/gap-722fa9d.log) used `bash scripts/verify.sh theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` on Lean 4.37.0-rc1, AArch64, with [pinned dependencies](../ENVIRONMENT.md). It reports only `propext`, `Classical.choice` and `Quot.sound`, both kernels accepting, 34,401 declarations checked and exit 0. I inspected the log. The coordinator owns the independent clean rerun.

## Outcome

**Accepted at `7621da7`.** No outstanding referee objection. W3 establishes an information loss for scalar forecasts. It leaves evaluation from the sampling laws and the broader research question open.
