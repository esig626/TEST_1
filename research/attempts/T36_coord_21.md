# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | T36_coord_21 / T36 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | a471c0a1f9d59d967d070b3d5f0bcfb80b3b0ed78c28611089655c750026f724 |
| Exact question and method | Prove explicit joint polynomial bounds for precision, queries, memory widths and work counters, separating the costs of external one-letter access. |
| Dependencies and their verification status | T19–20 precision, T28–29 and T32–35 implementation costs. Pending full verification. |

## Claims and history

**T36-P, sketch.** [ResourcePoly](../../Statement/ResourcePoly.lean) and [ResourceShape](../../Statement/ResourceShape.lean) at `1f24cdb` prove closure under sums, products, fixed powers, binary widths and polynomial substitutions. An input $a=(n,M,b,K,Q)$ may be replaced by the simultaneous schedule with confidence parameter $2Kn(n+1)M(M+1)$ and accuracy parameter $440M^3+Q$. The pilot substitution also replaces b by $\ell(4M)+n^2+b$ where the original b now represents tolerance bits. [ResourceSchedule](../../Statement/ResourceSchedule.lean) at `764983a` and [ResourceBounds](../../Statement/ResourceBounds.lean) at `d6675dd` give an explicit sum of the budgets for these three schedules, including $M^2$ pilot replies of $\ell(4M)+n^2+b+2$ bits. Initially those two factors were charged separately. [A21](A21_costview_01.md) identified the missing product.

**T36-C, sketch.** The setup, calls and slot inequalities include all off-diagonal pairs and the terminal scan. The first setup inequality proof omitted nonnegativity of $nd$ when collecting residual terms. Adding that fact fixed the proof without changing a budget. Caps for the gain and integer widths cover the full scan version of [T34](T34_register_01.md). [ResourcePay](../../Statement/ResourcePay.lean) at `41e65db` bounds both products in the truncated subtraction and the final numerator and positive denominator whenever the program completes. The required upper bound on the pool total is `Table.PoolSpec.le`. Its use requires the fixed replies in T33. One cannot reject a long execution simply because its estimate is inaccurate.

## Cost model and tightness

Let $U=(d+1)^2$, $V=(nd+1)^2$ and $g(v)=v(2+\ell(v))$. The explicit budgets consist of the following quantities.

* Preparation reserves $M^2[3U+(n+2)V+1]+4(nd+1)+n+1$ slots. Add $2M^2nVU+4(nd+1)+n+s+M+2$ to this for the setup charge. Prefix calls and random bits have the separate [T33](T33_coord_20.md) bounds.
* For each of N iterations use $g(M^2)+g(V)+ng(U)+nM\ell(d+2)+(2n+2)(R+1)$ for row summands, interval search and capped choices. Add $Mn(d+M+20)$ for [T35](T35_radix_01.md), $100(M+1)^4(\ell(MQ^2)+1)$ for gain arithmetic and one for the iteration. [T37](T37_scans_01.md) follows the actual short-row calls, including an aborted run.
* With $L=\ell(2M^2Q^4)$ the main width terms are $1+4(M+2)^2[L(N+1)+B]$ for trial arithmetic and $L[N(N+1)+N+1]+1$ for the accumulator. See [`operandBits`](../../Statement/ResourceSchedule.lean) for the sum P including indices and the other widths. The unit budget adds preparation, calls, all iterations, tape length and P. The work schedule multiplies units by $P^2$ and the storage schedule multiplies the number of retained integer slots by P and adds the padded tape.
* The checked assertions concern explicit counters, arithmetic identities and polynomial functions. Interpreting them as big-O bit costs assumes random access to packed arrays, shared forward tables, row indices computed arithmetically, bounded-size control operations and schoolbook arithmetic on the stated widths. External oracle computation, memory internal to that oracle, Lean elaboration and materializing a tree of all outcomes are excluded. Nothing here measures compiled machine time. A prefix request includes the pair, grid, precision and integer index. Fixed accurate dyadic replies are needed, chosen before the random tape. The pilot comparison uses dyadic replies too for the bit interpretation.

For some single k the sum is bounded by $(n+M+b+K+Q+2)^k$ even after both substitutions. Thus the upper bounds become $(n+\lceil e^{n\gamma}\rceil+b+K+Q+2)^k$ and $(n+\lceil n\gamma\rceil+b+K+Q+2)^k$. With polynomial auxiliary inputs the first is exponential in n and the second polynomial for fixed $\gamma>0$. Arbitrary b can dominate either. See A21 for more detailed schedule diagnostics. The constants can make even tiny cells infeasible. The law-based formula remains [W4](../manuscripts/fourier.md). Neither a fixed-precision test of zero nor a universal exact oracle algorithm follows. [W5](../manuscripts/precision.md) gives the relevant limitation.

The four tests, original mixture gap and finite confidence qualifications are those of [T33](T33_coord_20.md) on both grids. The budget theorem itself does not prove an approximation guarantee. [T38](T38_coord_22.md) separates scale-free tests 2–4 from the promised finite branch.

## Audit, formal verification and outcome

| Claim | Exact checked target in source | Review and verification |
| --- | --- | --- |
| T36-P,C | [`Resource.Input.measured : Measured`](../../Statement/ResourceBounds.lean) at `d6675dd` | [A21](A21_costview_01.md), compiled |
| T36-C | [`Resource.Input.payment : Payment`](../../Statement/ResourcePay.lean) at `41e65db` | [A21](A21_costview_01.md), compiled |

Both are conjuncts of [`MinimaxTesting.execution`](../../Statement/Execution.lean) at `33ce96d`. Run `bash scripts/verify.sh theorem Statement.Execution MinimaxTesting.execution` with the [pinned tools](../ENVIRONMENT.md). Axiom and independent replay pending.

## Classification replay on 2026-12-21

**Proved within the scope of `Resource.Input.Measured and Resource.Input.Payment` in [MinimaxTesting.classification](../../Statement/Classification.lean) at `c81c698`.** Its [Resolution](../../Statement/Resolution.lean) and [Execution](../../Statement/Execution.lean) components retain the full hypotheses. In the [pinned environment](../ENVIRONMENT.md) run `bash scripts/verify.sh theorem Statement.Classification MinimaxTesting.classification`. The [log](../logs/classification-c81c698.log) records the frozen checks, permitted axioms `[propext, Classical.choice, Quot.sound]`, Lean acceptance and independent replay of 55,477 declarations with exit 0. This supersedes earlier pending entries for the exported propositions. Diagnostic examples, separate sketches and machine performance estimates are excluded. See the [verification index](../VERIFICATION.md) for validation status.
