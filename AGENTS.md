# Codex instructions for direct mixture tensorisation

On `research/direct-mixture-tensorisation` there is one open problem. Prove or disprove tight tensorisation of [`Experiment.mixtureConverse`](Statement.lean#L87-L118) itself. Read the [active brief](research/direct/BRIEF.md), [shared board](research/direct/BOARD.md), [attempt template](research/direct/attempts/TEMPLATE.md) and [verification instructions](README.md#verification) before working.

The earlier programme under `research/strong-converse` is Plan B. Its brief, board, verdicts and theorem checks are historical records. They confer no completion status here. Do not pursue substitute converses, unrelated results or a comparison through the minimax error. A method is in scope only when it acts directly on the frozen mixture problem.

## When a research run is authorised

1. The coordinator checks the branch, frozen files and verification environment. Use the single active board. Publish each assignment and its attempt record together before work begins. Append the history of every attempt, including abandoned calculations and dead ends. Keep the mathematical labels `proved`, `sketch`, `heuristic` and `conjectural` separate from work status.
2. Assign independent agents to the construction and its negation under the same quantifiers and permitted resources. An independent scope reviewer checks the proposed Lean formulation against the brief before it is used to judge either route. Preserve the original problem and record the agreed statement and revision on the board.
3. Follow [all five stages](research/direct/BRIEF.md#research-procedure). No self audit. Check every claim independently, including literature and independent code for computational evidence. Only Lean verification, the transitive axiom audit and a successful independent Lean4Lean replay at the intended type qualify a proof or disproof as `proved`.
4. Write only from verified results or explicitly certified numerical computations. Map every theorem to its Lean declaration. Each preprint needs a fresh context referee and a clean repeat of the checks by the coordinator.
5. Enforce the [stopping rule](research/direct/BRIEF.md#persistence-and-closure). Do not settle for an easy comparison, a weak estimate, a failed method or an incomplete search. Continue all viable work on the direct problem. Before closure obtain an independent review for missed avenues and record the disposition of every avenue. Only a verified construction or a verified impossibility theorem covering the full target can close the problem.

## Repository boundaries

Keep `main`, `research/strong-converse` and its existing review unchanged. Protect `Statement.lean`, all files listed in `FROZEN.sha256`, the checksum list and integrity checks. Put new formal work in `Statement/Direct/` importing `Statement`. Put new records, logs and manuscripts in `research/direct/`. Preserve the historical evidence. Do not weaken the target, add axioms or assume the desired decomposition through an input.

Preparing this branch does not start a research run. When the user starts or resumes research, continue from the [handover](research/direct/BOARD.md#handover).
