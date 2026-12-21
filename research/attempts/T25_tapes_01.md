# Attempt record

[Board](../BOARD.md) · [Brief](../BRIEF.md) · [One-row proof](../../Statement/TapesRow.lean)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T25_tapes_01 / T25 |
| Agent and date claimed | tapes, 2026-12-21 |
| Starting revision | 0d4f21d9b38a698baa7357f25919cf283f6da60926bf3f51e3c95d0cba010bf8 |
| Exact question and method | Realize a depth-H adaptive tree of exact integer sampling calls by independent finite fair bits, and prove that its unconditional test probability is the recursive sum with local tape subweights. |
| Dependencies and their verification status | T18 RandomSampler and RandomTree. T21 tape_row uses the same unnormalized subweights. |

## Claims and history

The coordinator published this attempt at `fa3a4a5`. All mathematical claims here remain **sketch** pending independent review, the transitive axiom check and both replays.

### T25-R · sketch · padding and one successful draw

Fix natural numbers $H,B,R$. The uniform tape for an adaptive execution is
$\mathrm{Fin}\ H\to\mathrm{Fin}\ R\to\mathrm{Fin}\ B\to\mathrm{Fin}\ 2$,
of size $2^{HBR}$. A node with $C$ branches fixes weights $w_i\in\mathbb N$, a cumulative table $p$ satisfying T18's `IsPrefix` with $p(C)>0$, and a width $b\le B$. Its input is one block of $R$ trials with $B$ bits each. In every trial use the first $b$ bits. Splitting each trial by `Fin.appendEquiv` identifies the full block bijectively with a block of width $b$ and a block of width $B-b$. Uniform averaging over the second component leaves the first component uniform, including at $R=0$ or $b=0$.

Run `Random.sample` on the restricted block. By T18 either the result is failure or a valid index $i$ with $w_i>0$. The sampler reads at most $BR$ bits. For any $f:\mathrm{Fin}\ C\to\mathbb R$, give failure value zero. Decompose the test into indicators of the distinct successful outputs and sum over all tapes to obtain
$$\operatorname{mean}(f)=\sum_i \operatorname{Random.subLaw}(C,p,b,R,i) f(i).$$
This identity uses the actual counts of the bounded lookup. It requires no lower or upper bound on $2^b$ relative to $p(C)$. Such bounds are needed for approximation by the ideal integer law.

2026-12-21. Initial elaboration of T25-R required rewriting the product denominator in the correct order and exposing the projection of the input block. The corrected `bash .lake/obj TapesRow` exited 0 with no diagnostics. No mathematical obstruction arose.

## Independent audit and verification

All declarations use namespace `MinimaxTesting.Tapes` in the [pinned environment](../ENVIRONMENT.md). See the linked declaration for each exact theorem type. Development checks use the Pi's serialized launcher.

| Claim | Module and declarations | Source revision | Development check |
| --- | --- | --- | --- |
| T25-R | [TapesRow](../../Statement/TapesRow.lean) · `size`, `split_mean`, `cut_mean`, `call_spec`, `row_mean` | Pending publication | exit 0 |

## Handover

Compose these one-row identities over a depth-$H$ adaptive tree with early leaves, accounting for actual bit use and the omitted failure atom. The connection to concrete proposal generation and all statistical tests remains separate.
