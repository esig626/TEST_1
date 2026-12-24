# Codex instructions · Exact Rényi tensorisation

On `research/exact-renyi-all-orders` work only on the exact identity for all real orders above one. Read [the frozen question](research/exact/QUESTION.md), [Lean target](Statement/Exact.lean), [checks](research/exact/VERIFY.md) and [shared board](research/exact/BOARD.md). The inherited `research/BRIEF.md`, `research/BOARD.md` and `MinimaxTesting.MixtureTheorem` belong to a different project. Do not resume them or use their closing criteria here.

## 1. Pose

Stage 1 ends at the frozen definitions. Setting up, inspecting or checking this branch does not authorise a research run. Upon an instruction to begin or resume the run, follow stages 2 to 6 below. Use the pinned revision linked in the branch README. Never edit or replace the target, its definitions, the verification code, dependencies or the freeze records. All proofs belong in separate modules under `Statement/` importing `Statement.Exact`. If a genuine defect in the frozen problem is suspected, log it, preserve the original and refer it to the owner. Never silently change a quantifier or hypothesis.

**Only the exact product against mixture identity qualifies.** Exclude Fourier methods entirely, even inside a proof. Do not replace the denominator by a product, assume additivity, switch divergence direction, or offer an inequality, asymptotic formula, simulation or a testing corollary as the answer. No special family, restriction to rational or integer orders, positive weights or finite divergences may be imposed.

## 2. Attempt

The coordinator must establish one authoritative board on this branch. Before work starts, each agent requests a distinct ID, states its claim and scope and identifies the evidence it will produce. Publish the reservation and its [attempt file](research/exact/attempts/TEMPLATE.md) together on this branch before the agent begins. Serialise updates against the current branch head. On conflict, read the new head, reconcile records and retry without overwriting another agent's work. Never force push or rewrite history.

* Start separate construction and impossibility investigations in parallel. Assign a third agent to check the mathematical meaning of the frozen definitions independently of both. Use independent researchers, auditors and a coordinator. Do not treat separate messages from one agent as independent reviews.
* Give every approach a record, including failed, abandoned, duplicated and superseded approaches. Append dated entries. Record the argument, definitions, code, source revision, commands, output, failed step, remaining obligations and next approach. Log the reason for any retraction. Give a materially different approach a new ID.
* Label **each mathematical claim** with exactly one of `conjectural`, `heuristic`, `sketch`, `proved`. Start with `conjectural` if no evidence exists. Workflow state, including a dead end, is separate from the mathematical label. Record a refutation as its own claim with an explicit link to the original one. Reserve `proved` for stage 4.

## 3. Audit

For every claim, assign an auditor who did not develop it. The auditor first rederives the result, then compares the argument with the submitted proof and the exact Lean type. Try to break all quantifiers, endpoint conventions, changes of summation order, density versions, convergence and singular cases. Check that the purported formula cannot depend on the sample size through a hidden choice or auxiliary domain. Check for circularity and excluded methods in all relevant dependencies.

Reproduce every numerical certificate from its inputs with independently written code and rigorous error control. An author script rerun is insufficient. Search primary literature for both the result and equivalent formulations. Record search terms, dates, links, precise locations, hypotheses and differences. Distinguish a prior identity, a consequence and an unlocated claim. Absence of a match cannot prove novelty. Record objections and responses on the board. Send every revision back for independent audit.

## 4. Verify

Follow [the verification instructions](research/exact/VERIFY.md). A proof or disproof counts only after the exact declaration, its dependencies and axioms have been checked, Lean's kernel accepts the proof, and Lean4Lean independently replays the same exported terms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Reject placeholders, admissions, extra axioms, unchecked computation, unproved premises and altered imports or verification tools. Each supporting result needs its own check and an auditor's comparison of its formal type with the written claim. A successful build alone is insufficient.

A positive resolution requires an explicit named recipe, a proof of its correctness and a proof of the frozen target. An impossibility resolution requires the exact negation of that target. Do not discharge the task with an excluded middle disjunction, a failed candidate or a negative result about a smaller class. Record the actual output and exit status of every check. A missing or failed replay leaves work open.

## 5. Write

Draft a manuscript only from verified mathematical results or explicitly certified numerical computations. Keep a [result map](research/exact/RESULTS.md) linking every theorem, lemma, proposition and corollary to its Lean module, declaration, exact revision, proof and replay logs. For any numerical statement record input data, reproducible code, certificate, error analysis and independent reproduction. A certified computation cannot replace a proof of the universal identity or its negation. Clearly separate attribution to prior work from the claims established here.

## 6. Validate

Give each preprint to a referee agent with a fresh context, no role in its construction and no inherited research conversation. Supply the frozen problem, paper, result map, sources and reproducible proof materials. Ask the referee to challenge the scope, dependencies, correctness, citations and any novelty claim. The coordinator must independently check out the recorded revision afresh and rerun the checks for the statement, every mapped result and the final verdict. Log both reviews, resolve every objection, and repeat the affected audits, checks and referee review after changes.

## Persistence and closure

An apparently easy answer must survive exactly the same scrutiny as a difficult one. Follow it through to a verified resolution. Do not stop at an informal identity, a plausible argument, a special case, numerical success or a partial formalisation. If a method fails, record exactly what failed and pursue a genuinely different avenue. If the current list runs out, have an independent agent recheck the failures, look for missing approaches in the literature and challenge assumptions shared by the attempts. Reopen promising routes and continue without waiting for another prompt.

Before closure, require the coordinator and a separate reviewer to account for every recorded avenue as resolved, superseded by a verified result, or exhausted with reasons. No fixed number of attempts, lack of time, missing tool or exhaustion of ideas proves impossibility. Close only after a complete positive or negative resolution and stages 3 to 6. If the environment forces an interruption, preserve the latest commit, outstanding obligations, failed checks and precise next action. Keep the problem open. Resume from that handover.
