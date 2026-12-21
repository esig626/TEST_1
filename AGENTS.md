# Research instructions for Codex

When asked to begin or continue research, read the [original formulation](README.md), [frozen statement](Statement.lean), [research brief](research/BRIEF.md) and [shared board](research/BOARD.md). Follow the five stages in the brief. Claim work on the board and keep an [attempt record](research/attempts/TEMPLATE.md) for every approach, including failed ones.

Preserve the files in [FROZEN.sha256](FROZEN.sha256), the checksum list and its integrity check. Put proofs in separate files importing `Statement`. Keep the original definition of $e_n^\star$ and the full optimisation in the mixture converse. Record unproved dependencies explicitly.

Once authorised, start constructive work and the [independent impossibility investigation](research/BRIEF.md#independent-investigation-of-impossibility) in parallel with different agents. Use the same [four tests of tightness](research/BRIEF.md#four-tests-of-tightness) and [cost criteria](research/BRIEF.md#computational-usefulness) in both investigations. Neither team may audit its own claims.

## When a research run is authorised

1. The coordinator checks the [verification setup](README.md#verification) and the latest board. Keep one shared copy of the board. Each agent submits a claim with its own attempt ID. The coordinator publishes each claim and its record together, one update at a time, before the attempt starts. A local copy on an isolated branch does not reserve work.
2. Start T1 and I1 independently. Assign F1 to another agent when available. F1 has the [supplied proof](research/reference/mixture_proof.tex) as a starting point. T1 and I1 may explore conditional arguments while F1 is open. List any unproved dependencies explicitly.
3. Before comparing conclusions, record the permitted inputs, the cost model, the growth law, the sequence of experiments and the exact test being considered. Match the scope of the positive and negative claims. An obstruction for one choice of summaries cannot rule out methods using richer inputs.
4. Use separate files for each attempt. For every result record the exact theorem type, module, declaration, source revision and replication commands. Send it to an independent auditor. If a required review or check is unavailable, leave it pending and continue independent work.
5. At each handover record the latest revision, open objections and next action on the board. On resumption, read the board and existing records before repeating any work.

## When to continue

Apply the [completion criteria](research/BRIEF.md#persistence-and-completion) throughout an authorised run. Treat a bound that meets only some requirements, a restricted counterexample or a proof of F1 alone as partial progress. Keep pursuing the outstanding requirements without waiting for another prompt. When a method fails, record the reason and pursue a materially different approach. The coordinator must review the [remaining avenues](research/BOARD.md#research-avenues) before reporting completion.

If work is interrupted, leave the problem open and record exactly where to resume. A time limit, a lack of new ideas or a failed proof search gives no mathematical evidence of impossibility.

Setting up or reviewing the repository does not start a research run.
