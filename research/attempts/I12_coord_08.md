# Attempt record

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I12_coord_08 / I12 |
| Agent and date claimed | coord, 2026-12-21 |
| Starting revision | 6cf1e751d7db3c5eae19d097ad21bc4a0fe3bc1fa22c2c82add05d2c5120dd7a |
| Exact question and method | Seek incompatible coarse finite answers under deterministic exact unary queries with a shared positive scale by altering low-order agreement moments. |
| Dependencies and their verification status | L2-B obstruction. Separate audit and verification needed. |

## Claims and attempt history

**I12-A, heuristic, inconclusive.** In the [exact scalar trace model](I16_agree_05.md) consider all methods with polynomially many adaptive deterministic scalar expectations of the normalized one-draw likelihood vector. The reference law is the hidden mean, and the common overlap scale can be public. The intended obstruction needs disjoint intervals $[1-\sqrt{1-r},r]$ for two indistinguishable cell risks. Increasing the order of matched coordinate projections in the word construction does not directly supply this. The signed binomial difference in agreement events may be nonzero while it is much smaller than the width of a common acceptable interval. In the explicit I16 construction the public estimate in [I16-C](I16_agree_05.md) even works for the whole matched class. [A11](A11_cost_02.md) examined how the same difficulty can arise with relative comparisons in I17. See those records for precise revisions and the unverified scope of the latter observation.

**I12-B, conjectural.** Replace a fixed uniform comparison distribution by two correlated sparse subfamilies of words, aiming to preserve low-dimensional projections within each family while changing the probability of at least one agreement across independent draws. No construction established the needed multiplicative gap after enforcing exact adaptive replies. The first obstruction is that pairwise intersections under independent draws are determined by squared projection masses. Matching the projections controls these intersections as well. Randomly relabeling a structured code must preserve a sufficiently large gap *after* the positive correction and must defeat unary tests of membership in the selected class. No lower bound on the gap has been obtained. [I18](I18_correlated_01.md) pursues distinct geometric constructions.

## Tests, audit and outcome

There is no claimed disproof. Test 1 stays open for general fixed-scale exact queries. This attempt supplies no incompatible lower or upper exponents, rate sets, boundary behavior or sample sizes on either grid, for any positive rate. The full scalar benchmark has its separate [I3 limitation](I3_formal_02.md). The polynomial budgets, degrees and growth substitutions of [I16](I16_agree_05.md) and [I17](I17_mask_03.md) only exclude the accuracies stated there. Randomized queries and richer access also remain open. No new computational evidence or formal result. Review of the quantitative obstructions is in A11. Independent audit and both replays would be needed for a new coarse obstruction.
