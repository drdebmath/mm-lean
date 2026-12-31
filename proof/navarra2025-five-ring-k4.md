# A missing unsolvable start in [Navarra2025Oblivious] (12 Nov 2026)

**For the authors of "Oblivious robots gathering on rings under round robin" (Navarra, Piselli;
arXiv v2).**  Section III's set UC of unsolvable starts for GATHERING misses one start with
`k = 4` robots, so Theorem V.1 (GATHERRING solves every start not in UC) fails there.

## The start

The ring of five nodes `v0 … v4`; four robots: `r0, r1` on `v0` (a tower, invisible without
multiplicity detection), `r2` on `v1`, `r3` on `v3`.  Occupied nodes `{v0, v1, v3}`: three
occupied nodes, a tower next to another occupied node.  Theorem III.3 states this kind of start
unsolvable for `k ≥ 5` only; with `k = 4` it is not in UC as written.

## GATHERRING loops

The configuration has two holes of size 1 (`v2`, `v4`), so no predicate other than `P1` holds and
task T1 runs; `n − 2 = 3` nodes are occupied and not consecutive, so in move `m1` a robot
neighbouring only one empty node moves toward its occupied neighbour (the robots of `v0` and
`v1`), and `r3` (two empty neighbours) does not move.  Round-robin order `r0, r2, r1, r3`:

| round | robot | move | configuration (`r0, r1, r2, r3`) |
|---|---|---|---|
| 0 | `r0` | `v0 → v1` | `v1, v0, v1, v3` |
| 1 | `r2` | `v1 → v0` | `v1, v0, v0, v3` |
| 2 | `r1` | `v0 → v1` | `v1, v1, v0, v3` |
| 3 | `r3` | stays | `v1, v1, v0, v3` |
| 4 | `r0` | `v1 → v0` | `v0, v1, v0, v3` |
| 5 | `r2` | `v0 → v1` | `v0, v1, v1, v3` |
| 6 | `r1` | `v1 → v0` | `v0, v0, v1, v3` |
| 7 | `r3` | stays | `v0, v0, v1, v3` = the start |

Every configuration has occupied nodes `{v0, v1, v3}`, so the run repeats forever (the
alternation of Theorem III.2 i), with `r3` a bystander).  Every move here is determined (no
symmetric view is involved).

## No algorithm gathers it

The start is unsolvable for **every** algorithm, not only for GATHERRING: for every rule (a
function of the robot's snapshot, no multiplicity detection) there is a round-robin order and a
choice of orientations under which the robots never gather.  Machine-checked in Lean 4 with
Mathlib (`MobilityMatters/Survey/GatheringObliviousGraphs/RingRRFive.lean`,
`no_rule_gathers_five_four`, standard axioms only): a decision tree over the rule's answers at
the views that occur (352 nodes, 235 leaves), each leaf an order and an explicit eventually
periodic run that never gathers; the tree is checked by the kernel and the checker is proved
sound.  The tree was found by `search/gathering-ring-rr/cert.py`.

The start with the tower on the isolated node (`v0, v1, v3, v3`) is gatherable, as the paper
remarks for `k ≥ 5`; and the 5-ring with four occupied nodes and `k = 4` (one robot per node) is
gathered by GATHERRING.  So the correction is: in Theorem III.3 read `k ≥ 4` instead of `k ≥ 5`.
Exhaustive simulation of GATHERRING (every start of the corrected class, every round-robin order,
adversarial orientations) found no other failure for `n ≤ 8`, `k ≤ 4` (`k ≤ 6` for `n ≤ 5`),
and dispersed starts `n ≤ 9`, `k ≤ 5` (`search/gathering-ring-rr/gring.py`).
