# Attempt record

[Shared board](../BOARD.md) · [Brief](../BRIEF.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I9_agree_01, I9 |
| Agent and date claimed | agreement, 2026-12-21 |
| Starting revision | `c4a92e0454a5c77b199fb56561c6b86a8f392c3faace45326eda39c5b8f627de` |
| Exact question and method | Formalize the agreement count separation in [L2-C](L2_lit_01.md). Use binomial moments and alternating sums to derive a formula and a finite gap bound under explicit assumptions. |
| Dependencies and their verification status | Frozen Statement and pinned Mathlib. L2-C is a sketch motivating the assertion. Word realization, variance, correction, embedding and complexity claims are separate. |

## Claims

For a finite set of seeds with weights $p$ and a count $K$ taking nonnegative integer values, write $p[K=k]$ for the weight on the indicated count. Let $a_j=\binom qj/q^j$, $S_t=\sum_{j<t}(-1)^j a_j$. Matching through $m$ means $\sum_x p_x\binom{K(x)}j=a_j$ for every $0\le j\le m$. The zeroth condition gives total weight one.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I9-F | For integers $1\le t\le q$, assume matching through $t$ and $K<t$ or $K=q$ on the support. Then $p[K=q]=q^{-t}$ and $p[K=0]=S_t+(-1)^t\binom{q-1}{t-1}/q^t$. Signed weights are allowed. | sketch | The top moment determines the collision mass. Sum the truncated binomial identity below. | Mathlib |
| I9-G | For $t\ge2,\ q\ge4t^2$ under I9-F, any nonnegative weights $u$ and count $J$ matching through $t+1$ have $1/(4t!)\le\lvert u[J=0]-p[K=0]\rvert\le 1/t!$. The reference count may exceed $q$. | sketch | Two adjacent alternating truncations and a descending factorial bound. | I9-F |
| I9-W | For every finite field of size $q\ge4t^2$, $t\ge2$, evaluate the polynomial with $t$ independent uniform coefficients at every field element. Apply arbitrary fixed coordinatewise symbol permutations, shared across two independent draws. The projections of size $j\le t$ are uniform. Their agreement count obeys both formulas of I9-F and both bounds of I9-G against independent uniform words, whose no-match probability is $(1-1/q)^q$. | sketch | Polynomial roots give injectivity on each $t$-set. Equal cardinalities give surjectivity. Sum over witnesses of agreement. | I9-F, I9-G and Mathlib |

**I9-F and I9-G.** For $k>0$, the signed binomial sum up to index $m$ is $(-1)^m\binom{k-1}m$ by Pascal's identity. At $k=0$ this sum is one. Taking $m=t-1$ leaves only the count $q$ in the correction to $S_t$ for $p$. For $u$, take $m=t,t+1$. The signed remainder $(-1)^t(u[J=0]-S_t)$ lies between $a_t-a_{t+1}$ and $a_t$. The correction to subtract is $(t/q)a_t\le a_t/4$. The adjacent term is at most $a_t/3$ and $1\ge t!a_t\ge(1-t/q)^t\ge 1-t^2/q\ge3/4$. These inequalities give both claimed constants.

**I9-W.** On $t$ positions equality of images implies equality of evaluations, since each symbol map is a permutation. Distinct degree-$<t$ polynomials cannot agree there. The map on seeds is therefore a bijection to the $q^t$ symbol vectors. Repeatedly summing over one extra coordinate gives uniformity for all smaller sets. For a fixed $j$-set the chance of agreement of two seeds is $q^{-j}$. Summing these probabilities over all such sets gives the binomial moment. The reference law on all words has this property through $q$. Its $S_{q+1}$ is the binomial expansion of $(1-1/q)^q$.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, claim `4ec048d`, source `d62627a` | Formalize moments and alternating corrections for arbitrary finite counts. | I9-F and I9-G compiled. | Count hypotheses alone give no explicit words. | Neither the collision mass nor a bound on the reference count needs to be assumed. |
| 2026-12-21, `902ac74` | Realize the hypotheses from a finite field. | I9-W compiled. | No estimate for a random choice of the permutations is in this theorem. | Arbitrary deterministic permutations work for both agreement formulas. |

## Tightness and cost

I9 concerns an auxiliary pair of words. It does not supply a converse or a legal experiment. The full mixture $B$ is compared below with $E=e_n^\star$, $S=1-E$ using [F1](F1_formal_01.md) and [I3](I3_formal_02.md). Both ceiling paths refer to a fixed array indexed by cells and every $\gamma>0$.

| Test | Full mixture compared with $E$ | I9 scope | Evidence or unresolved gap |
| --- | --- | --- | --- |
| Finite sample guarantee | $1-\sqrt{S}\le B\le E$ | No risk bound. | A gap in an event probability does not force disjoint admissible risk intervals. |
| Error exponent | Lower and upper limits preserved on both grids. | No exponent implication for either grid. | A reduction to legal experiments is still needed. |
| Success exponent | The exponential grid can lose half of both limits. Both linear limits vanish. | No exponent implication for either grid. | Agreement gaps do not quantify the effect on success. |
| Rate sets | Both limits transfer, including all boundary memberships in both grids. | No rate-set implication for either grid. | The word laws are auxiliary. |

The formulas evaluate one known event probability given $q,t$, in the exact input model of [L2](L2_lit_01.md). They require no law oracle. The following estimates concern only arithmetic for these formulas. For the scaling columns take the L2 choice $q=\Theta(M^{1/8})$, $t=\lfloor\sqrt{\log q}\rfloor$. A single denominator $q^q$ suffices for both probabilities. Compute the small binomial coefficients by exact integer recurrences and the powers by repeated squaring.

| Quantity | General $n,M$ | Exponential ceiling | Linear ceiling |
| --- | --- | --- | --- |
| Formula size and one-observation integrals | $O(t)$ terms and zero calls. | $O_\gamma(\sqrt n)$ terms. | $O_\gamma(\sqrt{\log n})$ terms. |
| Free parameters, constraints and optimization dimensions | None once $q,t$ are fixed. | Same. | Same. |
| Work, precision and memory | $O(t+\log q)$ integer operations with a constant number of $O(q\log q)$-bit registers. | $O_\gamma(n)$ operations on $O_\gamma(ne^{n\gamma/8})$-bit integers. | $O_\gamma(\log n)$ operations on $O_\gamma(n^{1/8}\log n)$-bit integers. |

These size estimates describe one direct exact representation. No lower bound on computation follows.

## Impossibility and recovery

All agreement moments through $t$ can coincide while the no-agreement probability differs by at least $1/(4t!)$. For this particular pair, the full-match event also distinguishes the laws. L2 permits far more general adaptive one-observation scalar probes. Controlling their discrepancies, correcting them to exact equality, and transferring the separation to a legal family remain separate tasks. No lower bound for that access model is claimed here.

## Independent audit

[A7-I9](A7_scope_01.md) reconstructs I9-F and I9-G by interpolation and the signed residual, including signed weights and an unrestricted reference count. See A7 for boundary diagnostics and source comparisons. [A8-W](A8_methods_01.md) reports no objection to the word construction at `902ac74`, including the projection argument and size conditions. Kernel verification is tracked separately. No numerical evidence is needed by these proofs.

## Formal verification

The linked lines give the exact Lean types at the indicated revisions. The first module is from `d62627ad4b9dca871a2d365960c3ac7ab49e04291a036697ae92ac801bc12638` and the second from `902ac743c81e2355c2de6664fd62ffbeee2a826f2e6d0d1992dc0430f62eed9f`. Lean 4.37.0-rc1, pinned Mathlib. Both final local runs below returned exit status 0 and empty output. These serialized checks cover elaboration only.

```sh
bash .lake/obj Agreement
bash .lake/obj AgreementWords
```

| Claim ID | Exact Lean type | Revision, module and declaration | Verification command | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I9-F | [mass_formula](../../Statement/Agreement.lean#L88-L93) | `d62627a`, `Statement.Agreement`, `MinimaxTesting.Agreement.mass_formula` | `bash scripts/verify.sh theorem Statement.Agreement MinimaxTesting.Agreement.mass_formula` | Pending | A7 |
| I9-G | [count_separation](../../Statement/Agreement.lean#L189-L194) | `d62627a`, `Statement.Agreement`, `MinimaxTesting.Agreement.count_separation` | `bash scripts/verify.sh theorem Statement.Agreement MinimaxTesting.Agreement.count_separation` | Pending | A7 |
| I9-W | [polynomial_separation](../../Statement/AgreementWords.lean#L210-L221) | `902ac74`, `Statement.AgreementWords`, `MinimaxTesting.Agreement.polynomial_separation` | `bash scripts/verify.sh theorem Statement.AgreementWords MinimaxTesting.Agreement.polynomial_separation` | Pending | A8 |

## Outcome

The finite-field event part of L2-C has compiled through `902ac74`. Verification remains pending. The next step is the [variance bound](I10_agree_02.md) for random coordinate permutations to enable application of [I8](I8_correct_01.md). See the [board](../BOARD.md#research-avenues) for subsequent attempts.

## Joint replay update

On 2026-12-21 the [exact conjunct `WordResults`](../../Statement/CostObstruction.lean) of `MinimaxTesting.costObstruction` at `e6d5475` passed `bash scripts/verify.sh theorem Statement.CostObstruction MinimaxTesting.costObstruction` in the [pinned environment](../ENVIRONMENT.md). The [log](../logs/cost-obstruction-e6d5475.log) records the standard three axioms, Lean acceptance, independent Lean4Lean replay of 45,393 declarations and exit 0. **Proved** within the named exported statement and its proof, including the dependencies used there. See [A11](A11_cost_02.md) and the linked earlier independent audits. Separate extrapolations and broader model claims have no such status. In particular the cost obstruction leaves coarser and randomized evaluations open.
