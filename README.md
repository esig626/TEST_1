> **24 December 2026 · Proved for every real order above one.** The named [construction](Statement/Construction.lean) and the frozen positive target passed both kernels and independent clean reproduction. The [referee](research/exact/attempts/R001.md) accepted the [preprint](research/exact/manuscript/Exact_Renyi_Tensorisation.pdf). See the [result map](research/exact/RESULTS.md), [paired checks](research/exact/reviews/ProofChecks.md) and [reproduction commands](research/exact/reviews/Reproduction.md). The original Stage 1 description and launch instructions below are preserved as a historical record.

# Exact Rényi tensorisation for every real order above one

[Question](research/exact/QUESTION.md) · [Frozen Lean 4 statement](https://github.com/esig626/TEST_1/blob/3690fdd415084fe62127b54ecb93b8ee35610d9fb22b29faf88501bb6f865f76/Statement/Exact.lean) · [Agent instructions](AGENTS.md) · [Board](research/exact/BOARD.md) · [Verification](research/exact/VERIFY.md)

**Stage 1 complete. Research open.** This branch is dedicated to the divergence from one product law to a mixture of product laws. The two possible verdicts are a verified exact formula for the full range of orders or a verified impossibility theorem for the frozen class. No solution is supplied here.

$$
D_\lambda\!\left(R_c^{\otimes n}\,\middle\Vert\,\sum_{j=1}^M w_j R_j^{\otimes n}\right),
\qquad 1<\lambda<\infty .
$$

Find one explicit series in which the only occurrence of the sample size on the right is as an exponent of integrals over **one observation**. At order two recover each complete group of the supplied series. The weights, laws and measurable space are arbitrary. A bound, a partial range of orders or a Fourier argument cannot settle this question.

The [freeze commit](https://github.com/esig626/TEST_1/commit/3690fdd415084fe62127b54ecb93b8ee35610d9fb22b29faf88501bb6f865f76) is the permanent reference. Use the commit, even if a later branch head disagrees. [Statement.lean](Statement.lean) supplies the existing definitions of the experiment and divergence. [Statement/Exact.lean](Statement/Exact.lean) specifies the new question. The original project's tasks are inactive here.

## Start a Codex research run

Use the following prompt on this branch when ready.

> Work only on `research/exact-renyi-all-orders` in `esig626/TEST_1`. Read `AGENTS.md`, `research/exact/QUESTION.md`, `Statement/Exact.lean`, `research/exact/VERIFY.md` and `research/exact/BOARD.md`. Check the freeze against commit `3690fdd415084fe62127b54ecb93b8ee35610d9fb22b29faf88501bb6f865f76`. Begin stage 2 or resume the open work. Coordinate independent agents, claim each attempt on the shared board and record all failures. Resolve the exact product against mixture identity for every real order above one. Fourier methods are excluded. Do not stop at a bound, a plausible shortcut or a partial result. Follow stages 2 to 6 through a verified theorem or a verified impossibility result, independent audit and final validation. Never change the frozen problem.

[Setup checks](research/exact/SETUP.md) only establish that the definitions can be checked and replayed. A research run begins separately. Use the [result map](research/exact/RESULTS.md) for verified claims.
