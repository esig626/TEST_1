# Proof and verification map for Theorem 4(i)

The verified result is `MinimaxTesting.Theorem4.impossible : ¬ MinimaxTesting.Theorem4.Target.{u}` in [Result.lean](../../Statement/Theorem4/Result.lean). **Label · proved.** The proof revision is [f6a5646](https://github.com/esig626/TEST_1/commit/f6a56461e04e53512552b8025f2c404d5a324ef907142fc51658454a112ca31d). The [frozen target](../../Statement/Theorem4/Target.lean) is unchanged from 006be7b. The theorem refutes the conjunction required of one procedure.

* [Exact type, axiom audit and both kernel replays](logs/disproof-f6a5646.log) cover one export of 28,083 declarations. The official command exited 0 on Lean 4.37.0-rc1, commit 0b77e12952ad39077d80d8bd6b66d601f225c321. Lean4Lean checked the same export. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
* [Individual types, universes, origins and transitive axioms](logs/types-f6a5646.jsonl) and [individual type and proof offsets](logs/inventory-f6a5646.tsv) identify each public theorem below in the checked export. Each has label **proved** at its recorded Lean type. The common export SHA256 is `a2fba786ea5d854b3222667ab86c634297fbbc13e7b1394c03b15796bbc76d2a`.
* [Reproduction instructions](checks/README.md) and [independent coverage audit](attempts/T4-042.md) explain how to regenerate the export and verify all explicit source theorems, including 61 private helpers. Each theorem has a distinct proof record. The kernels check these together in dependency order.
* Independent assembly reviews cover [matching and guard conditions](attempts/T4-038.md), [tails and forcing](attempts/T4-039.md), [fixed families](attempts/T4-040.md) and [scope and alternative approaches](attempts/T4-041.md). Earlier reviews and failures are preserved in the linked attempts.

## Supporting declarations

Each entry below is relative to `MinimaxTesting.Theorem4`. [Frame.lean](../../Statement/Theorem4/Frame.lean) supplies the shared site and law definitions from [T4-033](attempts/T4-033.md). The disproof does not rely on the separate finite-converse implication from T4-009.

| Attempt | Source module | Theorems in the checked export |
| --- | --- | --- |
| [T4-016](attempts/T4-016.md) | [Matching](../../Statement/Theorem4/Matching.lean) | `Matching.freeze` |
| [T4-018](attempts/T4-018.md) | [Block](../../Statement/Theorem4/Block.lean) | `Block.rigid` |
| [T4-019](attempts/T4-019.md) | [Guard](../../Statement/Theorem4/Guard.lean) | `Guard.at_most_one`, `Guard.exists_guard` |
| [T4-020](attempts/T4-020.md) | [Rows](../../Statement/Theorem4/Rows.lean) | `count_log_five`, `not_preserves_of_rows` |
| [T4-021](attempts/T4-021.md) | [Pivots](../../Statement/Theorem4/Pivots.lean) | `Matching.Batch.avg_step`, `Matching.Batch.refine_one`, `Matching.Batch.refine_two`, `Matching.iterate`, `Matching.paired` |
| [T4-022](attempts/T4-022.md) | [Signs](../../Statement/Theorem4/Signs.lean) | `Signs.comparisons` |
| [T4-023](attempts/T4-023.md) | [Margins](../../Statement/Theorem4/Margins.lean) | `Margins.separation` |
| [T4-024](attempts/T4-024.md) | [Atoms](../../Statement/Theorem4/Atoms.lean) | `Atoms.mass_nonneg`, `Atoms.term_zero`, `Atoms.term_ratio`, `Atoms.densities_eq`, `Atoms.query_eq`, `Atoms.event_iff`, `Atoms.original_eq`, `Atoms.original_ratios` |
| [T4-026](attempts/T4-026.md) | [Patterns](../../Statement/Theorem4/Patterns.lean) | `Patterns.prod_one`, `Patterns.prod_two`, `Patterns.one`, `Patterns.zero_one`, `Patterns.two`, `Patterns.all` |
| [T4-027](attempts/T4-027.md) | [Schedule](../../Statement/Theorem4/Schedule.lean) | `Schedule.eventually_data` |
| [T4-028](attempts/T4-028.md) | [Table](../../Statement/Theorem4/Table.lean) | `Atoms.mass_table`, `Atoms.mass_table_outside`, `Atoms.query_table`, `Atoms.range_mass`, `Atoms.sum_mass_le`, `Atoms.mass_outside_eq_zero` |
| [T4-029](attempts/T4-029.md) | [Leaves](../../Statement/Theorem4/Leaves.lean) | `Leaves.of_scale`, `Leaves.pad`, `Leaves.ratio_bounds`, `Leaves.principal`, `Leaves.auxiliary`, `Leaves.last` |
| [T4-030](attempts/T4-030.md) | [Tails](../../Statement/Theorem4/Tails.lean) | `Tails.high`, `Tails.low` |
| [T4-031](attempts/T4-031.md) | [Pin](../../Statement/Theorem4/Pin.lean) | `Pin.bulk`, `Pin.leaf` |
| [T4-032](attempts/T4-032.md) | [Labels](../../Statement/Theorem4/Labels.lean) | `Labels.row` |
| [T4-034](attempts/T4-034.md) | [Force](../../Statement/Theorem4/Force.lean) | `Force.row` |
| [T4-035](attempts/T4-035.md) | [Bridge](../../Statement/Theorem4/Bridge.lean) | `Bridge.eval_eq` |
| [T4-036](attempts/T4-036.md) | [Realize](../../Statement/Theorem4/Realize.lean) | `Realize.high`, `Realize.low` |
| [T4-037](attempts/T4-037.md) | [Witness](../../Statement/Theorem4/Witness.lean) | `Frame.build` |
| [T4-037](attempts/T4-037.md) | [Result](../../Statement/Theorem4/Result.lean) | `impossible` |

## Independent validation

The [preprint](manuscripts/query-obstruction.md) at [977d2bb](https://github.com/esig626/TEST_1/commit/977d2bbd0ae73766c05ba6c2411489f8b66b026b644a9b450dc3bf8e450c542f) received [fresh referee acceptance](attempts/T4-044.md). The [coordinator's clean repeat](attempts/T4-045.md) used a detached checkout of the exact proof revision above. The [project rebuild](logs/clean-build-f6a5646.log), [exact disproof and both replays](logs/clean-disproof-f6a5646.log) and [individual checks and comparisons](logs/clean-comparison-f6a5646.log) exited 0. The two exports were byte-identical. The type and inventory files were also byte-identical across the runs. These records include no numerical evidence about the probabilities. All constants in the theorem are checked in Lean.
