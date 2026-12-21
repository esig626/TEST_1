# Formal verification index

[Board and reviews](BOARD.md) · [Hardware and pinned dependencies](ENVIRONMENT.md) · [Frozen checksums](../FROZEN.sha256) · [Verification script](../scripts/verify.sh)

Each row identifies the exact command arguments and revisions for a single verification target. Follow the revision links for the captured output. A link marked **full** gives the lossless compressed output when the shorter log is an excerpt. Counts are the declarations checked by Lean4Lean, including dependencies. They overlap across targets.

| Scope | Arguments to `bash scripts/verify.sh` | First run | Independent repeat | Declarations |
| --- | --- | --- | --- | ---: |
| Frozen definition | `statement` | [ede2b48](logs/statement-ede2b48.log) | Covered by F1 | 25,032 |
| W1 | `f1 Statement.Formal MinimaxTesting.mixtureProof` | [a0bfb55](logs/f1-a0bfb55.log) | [9b2858b](logs/clean-f1-9b2858b.log) | 34,981 |
| W2 | `theorem Statement.Realization MinimaxTesting.Realization.realize_rates` | [c815492](logs/rates-c815492.log) | [9b2858b](logs/clean-rates-9b2858b.log) | 27,196 |
| W2 | `theorem Statement.Exponents MinimaxTesting.Transfer.comparison` | [9b2858b](logs/comparison-9b2858b.log) | [9b2858b](logs/clean-comparison-9b2858b.log) | 35,402 |
| W3 | `theorem Statement.GapRecovery MinimaxTesting.Gap.recovery` | [722fa9d](logs/gap-722fa9d.log) | [722fa9d](logs/clean-gap-722fa9d.log) | 34,401 |
| W4 | `theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis` | [01d1a31](logs/synthesis-01d1a31.log) | [01d1a31](logs/clean-synthesis-01d1a31.log) [full](logs/clean-synthesis-01d1a31.log.gz) | 53,521 |
| W5 | `theorem Statement.Precision MinimaxTesting.Precision.results` | [2c59026](logs/precision-2c59026.log) | [2c59026](logs/clean-precision-2c59026.log) | 28,011 |
| W6 | `theorem Statement.Certified MinimaxTesting.Experiment.certified` | [18ee791](logs/certified-18ee791.log) [full](logs/certified-18ee791.log.gz) | [119f6cb](logs/clean-certified-119f6cb.log) [full](logs/clean-certified-119f6cb.log.gz) | 53,564 |
| W7–8 | `theorem Statement.RateAndOracle MinimaxTesting.rateAndOracle` | [f2b5fa1](logs/rate-oracle-f2b5fa1.log) | [4a2bb88](logs/clean-rate-oracle-4a2bb88.log) [full](logs/clean-rate-oracle-4a2bb88.log.gz) | 33,114 |
| W9 | `theorem Statement.Streaming MinimaxTesting.streaming` | [e6d5475](logs/streaming-e6d5475.log) | [e6d5475](logs/clean-streaming-e6d5475.log) | 53,559 |
| W10 | `theorem Statement.CostObstruction MinimaxTesting.costObstruction` | [e6d5475](logs/cost-obstruction-e6d5475.log) | [e6d5475](logs/clean-cost-obstruction-e6d5475.log) | 45,393 |
| W11–12 | `theorem Statement.Computation MinimaxTesting.computation` | [4639118](logs/computation-4639118.log) | [4639118](logs/clean-computation-4639118.log) | 54,626 |
| W13–15, R3–4, T27–40 | `theorem Statement.Classification MinimaxTesting.classification` | [c81c698](logs/classification-c81c698.log) | [c81c698](logs/clean-classification-c81c698.log) | 55,477 |

## Reproduction and interpretation

Use a clean checkout at the indicated revision, retaining the pinned toolchain and package manifest. From the repository root run the script with the arguments in the table. For instance, the analytical criterion at `01d1a31` uses

```sh
bash scripts/verify.sh theorem Statement.Synthesis MinimaxTesting.FourierTests.synthesis
```

The verification script checks frozen contents, builds the named module, runs the transitive axiom audit, and replays the export. Successful rows use Lean 4.37.0-rc1 on Linux AArch64 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Both kernels accepted each linked successful target. The reported axiom list is `propext`, `Classical.choice`, `Quot.sound`. The statement check covers the definition only. The next row checks a proof of the frozen proposition.

Run `python3 research/check-evidence.py` with the local Git history to check the archived commands, commits, frozen inputs, audit and replay messages, counts and recorded digests. It reports any outstanding run and exits unsuccessfully while one is pending. It reads the saved outputs. Reproducing a proof requires the script above and both kernels.

Early runs took place in the working checkout while other work was active. The independent repeats use detached clean checkouts. When the two revision labels differ, the local Lean sources reachable from the target through its imports were compared between the revisions. The historical [interrupted Streaming build](logs/streaming-89c35fb-exit137.log) did not reach an audit and is excluded. See [H1](attempts/H1_coord_12.md) for the recovery.

Each manuscript gives the mapping from its results to declarations. The [W16 overview](RESULTS.md#formal-evidence) uses the same checked targets. Mathematical scope is reviewed separately. In particular, the existence of a finite tape in Computation and the counters for a concrete execution in Resolution are different statements. External costs of evaluating integrals are not measured by either kernel.
