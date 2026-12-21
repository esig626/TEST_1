# X1 coordinator record

[Board](../BOARD.md) · [Verification environment](../ENVIRONMENT.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | X1_coord_01 / X1 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 256d1601357d4fedd7de696b49bfd1d017313f6d54aec7f5d116283a1804aa80 |
| Exact question and method | Transfer lower and upper limits under pointwise multiplicative constants including zero probabilities. Connect the finite and asymptotic tests directly to the frozen risk. |
| Dependencies and their verification status | F1, T1 power comparison and N1. All pending separate verification. |

## Claims

**X1-C, proved.** At every frozen experiment, a dominating probability exists. For the mixture B and single-observation moment converse T of order M+2, both satisfy test 1, the stated threshold tests, test 2 and test 4. T also satisfies test 3. This holds for arbitrary eventual sequences, in particular both growth laws at every γ>0. The proof does not assert test 3 for B.

## Attempt history

2026-12-21, `3544ab0`. Extended nonnegative reals preserve exact zeros. An intermediate build coincided with Lake replacing a direct development olean. After rebuilding the dependency the file compiled. The replay target bundles the general existence and row implications with both sequence tests.

## Argument, tightness and cost

See [source](../../Statement/Exponents.lean) for the exact statement. Each row contains a lawful experiment, a dominating probability, its risk r, B and T. One can use the uniform mixture of individual laws on the observation space. The row relation permits changing every input with n. Arbitrary finite prefixes can be omitted. For each such row both scores lie in [1−√(1−r),r], 1−T≤2(1−r), and 1−√(1−B)≤T≤1−(1−B)². The finite threshold tests are in [N1](N1_coord_01.md).

For either error score the risk is sandwiched between the score and twice it. For T the same comparison in reverse holds for success. For 0≤x≤y≤2x≤2 with y≤1 the positive probability exponents differ by at most log(2)/n. A zero occurs simultaneously, giving infinity for both exponents. Adding a vanishing nonnegative sequence preserves both the extended liminf and limsup. Squeeze gives equivalence at either endpoint without assuming a limiting exponent. This applies without a rate condition, and so includes all boundaries under either law. These implications consume only a constant number of scalar operations per row beyond evaluation of B or T. Revision `9d3fb37` replaces the integrated expression by T3’s one-observation mixed-moment formula. Its unbounded expansion does not meet the size target. The Fourier and cost approaches remain separate.

## Independent audit and formal verification

`Statement.Exponents`, `MinimaxTesting.Transfer.comparison`, `3544ab0`. Direct compilation succeeded. `bash scripts/verify.sh theorem Statement.Exponents MinimaxTesting.Transfer.comparison` completed with exit 0 at `9b2858b` after the T3 extension. Only propext, Classical.choice and Quot.sound were used. Both kernels checked the combined statement, with 35,402 declarations counted by Lean4Lean. [Full log](../logs/comparison-9b2858b.log). [A2](A2_refcheck_01.md) recorded no outstanding mathematical objection. F1 proof and integrated power result are used internally, with no proof assumptions for either.

## Remaining work

Check the independent clean repeat. Transfer the result to an efficient tensorization and settle the full mixture success gap independently.
