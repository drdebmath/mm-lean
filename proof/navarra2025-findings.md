# Findings on [Navarra2025Oblivious] — 12 Nov 2026

**For the authors of "Oblivious robots gathering on rings under round robin" (Navarra, Piselli;
arXiv v2).**  While machine-checking Theorem V.1 in Lean 4 with Mathlib, we found one missing
unsolvable start, one false step in the proof of Lemma V.1, and a time bound that fails on the
6-ring under one reading of "epochs".  Theorem V.1 itself — GATHERRING gathers every start
outside the (amended) set UC in `O(n)` epochs — is now proved in Lean for every ring, with
standard axioms only.  Lean files: `MobilityMatters/Survey/GatheringObliviousGraphs/RingRR*.lean`.
Simulations: `search/gathering-ring-rr/`.  GATHERRING is read from Tables I–III as in
`RingRRRule.grMove` (Lean) and `gring.py` (an independent Python implementation of the same
reading).  **Not read:** the follow-up arXiv:2511.08222, which may already address these points.

## 1. A missing unsolvable start: `k = 4` on the 5-ring (Theorem III.3, Theorem V.1)

Start: 5-ring, robots `r0, r1` on `v0`, `r2` on `v1`, `r3` on `v3` (occupied `{v0, v1, v3}`, a
tower next to another occupied node).  Theorem III.3 calls this shape unsolvable only for
`k ≥ 5`.  Under the order `r0, r2, r1, r3` GATHERRING swaps the two nodes of the pair forever
(`proof/navarra2025-five-ring-k4.md`, the 8-round cycle).  **No rule** gathers it:
`RingRRFive.no_rule_gathers_five_four` (a kernel-checked decision tree over the rule's answers,
352 nodes); `RingRRFive.five_four_admitted_unsolved`, `RingRRFive.fiveRingException_start`.
**Correction:** in Theorem III.3 read `k ≥ 4`.  With it, Theorem V.1 holds on the 5-ring:
`RingRRSmall.five_pair` (one robot on each node of the pair: the pair merges into `p`) and
`RingRRSmall.five_four` (four single robots).

## 2. Lemma V.1: the statement holds, one step of the proof does not

The statement ("from `C` in `T1`, in less than `n` epochs, a configuration in `T2`, `T4` or `T5`")
holds in simulation with room to spare: longest stay in `T1` over every start of the class, every
order and every adversary choice is at most 1 epoch at `(n, k) = (6, 3), (6, 4), (7, 4), (8, 4),
(8, 5)`; 2 at `(9, 4), (9, 5), (10, 4)`; 2.5 at `(11, 4)`; 2.6 at `(11, 5)`; 3 at `(12, 4)`
(`t1stay.py`).  The proof's step "the biggest hole is enlarged" in each
epoch of `T1` (and "at the end of the first epoch … one unique biggest hole") is **false**:

11-ring, 8 robots `a` on 2; `b1, b2` on 3; `c` on 6; `d1, d2` on 7; `e1, e2` on 10.  Holes
`{0,1}`, `{4,5}`, `{8,9}` (three biggest, size 2).  Order `d1, c, d2, b1, a, e1, e2, b2`: rounds
1–5 swap robots inside the islands (each end steps away from its own biggest hole onto the other
end); round 6, `e1` between two biggest holes steps into `{8,9}` (adversary's choice); round 7,
`e2` steps to node 0 and node 10 empties; round 8, `b2` `3 → 2`.  Every configuration is in `T1`;
the biggest hole is still of size 2 after the epoch (`proof/gatherring-lemma-v1.md` §S5; replayed
by `v1_window.py example`).  Smallest: no such epoch for `n ≤ 10`.

What is true, and proved in Lean (`RingRRV1.lean`): **Theorem A** (`thmA`, `grow_window`): an
epoch that stays in case (iii) or in case (i) with one biggest hole grows the biggest hole;
**Proposition C** (`into_window`): from case (i) with several biggest holes, a robot steps into
one within an epoch; **landing** (`land_step`, `inv_of_land`): a step out of `T1` (outside two
holes of size 1) always keeps two holes, so it reaches `T4` or `T5`, never `o2`/`o3`; **exit
bound** (`t1_exit`, `v1Hyp`): `T1` (outside two holes of size 1) is left within `k(6n + 4)`
rounds, by a potential (size of the biggest hole; uniqueness; number of nodes of biggest holes)
that never grows and drops every two epochs.  This is `O(n)` epochs, not "less than `n`".

## 3. The time bound `n − 3` epochs (Theorem V.1)

Proved in Lean: at most `7n + 14` epochs (`k(7n + 12) + 2` rounds; `RingRRClass.time_le`; rows
`RingRRClass.obligation_Navarra2025Oblivious_ring_rr_0`, `…_distinct_0`), and `Ω(n)` for every
rule (`RingRRDistance.time_ge`).  Exhaustive simulation (worst over starts, orders and adversary
choices; `worst.py`):

| `n` | `k` | worst rounds | `(n − 3)·k` | |
|---|---|---|---|---|
| 6 | 5 (one robot per node, one empty node) | 18 | 15 | **exceeds** |
| 6 | 6 (full ring) | 22 | 18 | **exceeds** |
| 6 | 3, 4 | 7, 12 | 9, 12 | |
| 7 | 4, 5, 6, 7 | 13, 19, 24, 28 | 16, 20, 24, 28 | equal at `k = 6, 7` |
| 8 | 5, 6, 7 | 22, 29, 35 | 25, 30, 35 | equal at `k = 7` |
| 9 | 6, 7 | 33, 41 | 36, 42 | |
| 10 | 6, 7 | 35, 46 | 42, 49 | |

Also `n = 5`, `k ≤ 6`: within `2k`.  The 6-ring run with `k = 5`, start `0, 1, 2, 3, 4`, order
`0, 2, 4, 1, 3`: rounds 0–2 nobody moves (ends, and the node farthest from the hole, by the
6-ring rule of `m2`); round 3 robot 1 steps `1 → 2` away from the hole; then `T1` (rounds 4–6),
`T4` (7–11), `T5`–`T7` (12–16); gathered on node 1 at round 18, inside the fourth epoch.

So: **for `n ≥ 7`, `n − 3` looks right and tight** (reached exactly at `(7, 6)`, `(7, 7)`,
`(8, 7)`) **but unproved**; **on the 6-ring it is wrong by one epoch** if "in at most `n − 3`
epochs" means within `(n − 3)k` rounds (both excesses go through the 6-ring special case of
move `m2`).  Counting only the epochs completed before gathering (Lean's `epochTime`), the two
6-ring runs take 3 epochs and the bound holds.  These are simulation results, not Lean proofs.

## Literature check, 12 Nov 2026 (coordinator)

arXiv:2511.08222 (Cicerone, Di Fonso, Di Stefano, Navarra, 11 Nov 2025, "Gathering in Vertex- and Edge-Transitive Graphs without Multiplicity Detection under Round Robin") was checked from its abstract page: it treats infinite grids and hypercubes under round robin, not rings, and its abstract mentions no correction of the ring paper. Only the abstract page was read, not the full text; no erratum for the ring results was found.
