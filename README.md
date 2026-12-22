# Theorem 4(i) · Tensorise the converse only

[Research brief](research/theorem4/BRIEF.md) · [Shared board](research/theorem4/BOARD.md) · [Frozen Lean statement](Statement/Theorem4/Target.lean) · [Verification log](research/theorem4/logs/statement.log) · [Instructions](AGENTS.md)

**Resolved by verified impossibility in the frozen query model.** See the [preprint](research/theorem4/manuscripts/query-obstruction.md), [Lean result](Statement/Theorem4/Result.lean#L98) and [verification and independent validation](research/theorem4/verification.md). The initial inspection status in the original brief is historical.

Can the probability below be bounded from below using only integrals over one observation, while preserving every error guarantee in the converse of Theorem 4?

$$
\mathbb E_{R_c^{\otimes n}}\!\left[\mathbf 1\!\left\{\frac{1}{n}\sum_{i=1}^n\log\frac{r_c(X_i)}{q(X_i)}\leq\gamma-\frac{\log n}{n}\right\}\right].
$$

Keep the original threshold, one common auxiliary measure before minimising over the hypotheses, and the lower limit for $M_n=\lceil e^{n\gamma}\rceil$. The [brief](research/theorem4/BRIEF.md) states what is known and how to assess a proposed solution. Achievability and both earlier research programmes are outside this branch.

## Frozen formulation

The [freeze commit](https://github.com/esig626/TEST_1/commit/006be7b71aacbb22f820b345e52a63edc265e5af4c25d6be462ec4cfd348296e) fixes the statement, its imports, toolchain and verification gates. The [target](https://github.com/esig626/TEST_1/blob/006be7b71aacbb22f820b345e52a63edc265e5af4c25d6be462ec4cfd348296e/Statement/Theorem4/Target.lean) is `MinimaxTesting.Theorem4.Target.{u}`. Never edit it or regenerate its checksums. A changed formulation is a different problem.

## Verification

Use the [pinned toolchain](lean-toolchain), the committed Lake manifest and a clean checkout. Fetch full history if the freeze commit is missing. Before trusting a branch copy of the checker, compare it to the pinned revision.

```bash
git diff --exit-code 006be7b71aacbb22f820b345e52a63edc265e5af4c25d6be462ec4cfd348296e -- Statement/Theorem4/Target.lean research/theorem4/FROZEN.sha256 scripts/theorem4.sh scripts/Theorem4Audit.lean
bash scripts/theorem4.sh integrity
bash scripts/theorem4.sh statement
```

The first two commands check file integrity. The last explicitly builds the definition, audits its transitive dependencies and replays the same export with Lean's kernel and Lean4Lean. The [recorded run](research/theorem4/logs/statement.log) checked 24,917 declarations. **This checks the question only.** The inherited `bash scripts/verify.sh statement` checks the older mixture formulation.

After authorisation, put proofs in separate files importing `Statement.Theorem4.Target`. The following are command patterns for future submissions. Replace the example module and declaration names. Use the applicable verdict mode only.

```bash
bash scripts/theorem4.sh proof Statement.Theorem4.Result MinimaxTesting.Theorem4.solution
bash scripts/theorem4.sh disproof Statement.Theorem4.Result MinimaxTesting.Theorem4.impossible
bash scripts/verify.sh theorem Statement.Theorem4.Support MinimaxTesting.Theorem4.supportingResult
```

The [type checker](scripts/Theorem4Audit.lean) requires exactly the frozen proposition for a proof or its negation for a disproof, at an arbitrary universe level and with no additional premises. The third command checks supporting theorems individually. Audit their mathematical scope independently. Preserve the exact revision, command output and exit status. The [brief](research/theorem4/BRIEF.md) separately requires verification of evaluation costs, other supporting results and independent review.

## Previous work

The [original experiment](Statement.lean), [strong converse results](research/RESULTS.md) and [direct mixture records](research/direct/BOARD.md) remain available as references. Only the [Theorem 4 board](research/theorem4/BOARD.md) is active here.
