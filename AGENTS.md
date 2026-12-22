# Theorem 4(i) only

On `research/theorem-4-converse`, the only assignment is to tensorise the converse condition of Theorem 4. Read the [brief](research/theorem4/BRIEF.md), [board](research/theorem4/BOARD.md), [frozen Lean statement](Statement/Theorem4/Target.lean), [attempt template](research/theorem4/attempts/TEMPLATE.md) and [checks](README.md#verification).

**Inspection hold.** Setup does not authorise research. Do not claim work, start agents, attempt proofs, run experiments or draft a manuscript until the user explicitly starts the run. The coordinator then records that authorisation on the board before opening assignments.

## During an authorised run

1. Confirm the branch and the [freeze commit](https://github.com/esig626/TEST_1/commit/006be7b71aacbb22f820b345e52a63edc265e5af4c25d6be462ec4cfd348296e). Check integrity and the statement. An independent reviewer must compare the type and computational scope with the original question. Any discrepancy is a blocker to report. Never edit the frozen statement, its dependencies or the checks to resolve it.
2. Use only [this board](research/theorem4/BOARD.md). Publish each assignment and its attempt record in the same commit before work starts. Record every revision, failure and dead end. Use exactly one of `proved`, `sketch`, `heuristic`, `conjectural` per claim. No self audit.
3. Follow the six stages and the persistence rule in the brief. Independent agents must try to break each claim, rederive it, reproduce any computational evidence with separate code and check the literature. A weak answer, a restricted counterexample or a failed search leaves the problem open.
4. Require the exact frozen type or its literal negation, standard axioms only and both kernel replays. A construction must identify the actual procedure and separately prove its evaluation, error and cost claims. A bare existence result, a formal identity or a count of integrals alone is insufficient.
5. Every manuscript result must be mapped to its Lean proof or explicitly certified numerical evidence. Require an independent referee in a fresh context for every preprint and a clean rerun by the coordinator.

Keep new proofs in separate modules under `Statement/Theorem4/` importing `Statement.Theorem4.Target`. Put records, logs, independent checks and any eventual manuscripts under `research/theorem4/`. Leave the other branches, their historical boards and the original formulation alone. Never start achievability or resume the two older programmes on this branch.
