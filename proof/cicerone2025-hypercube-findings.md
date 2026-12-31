# Gathering on hypercubes under round robin: two remarks on algorithm A_H

*To the authors of S. Cicerone et al., "Gathering in graphs under round robin" (arXiv v1),
Section 5.  12 Nov 2026.*

We simulated algorithm A_H in the model of Section 2 (oblivious, disoriented, anonymous robots;
no multiplicity detection; round-robin scheduler).  The order of activation and every choice the
algorithm leaves open ("any robot", "an arbitrary neighbour", and which of several symmetric
robots moves) were left to the adversary.  Task T1 is Figure 6, read at 600 dpi.  Tasks T2–T8
never failed.  Two points concern Task T1.  Code and logs: `search/hypercube-ah/` (README).

Coordinates: a node of `Q_3` is `(x, y, z)`, with x to the right, y up and z to the back of the
drawings of Figure 6.

## 1. Class 4.4: the robots on the inner nodes can swap for ever

Class 4.4 is the path `(0,0,1) – (0,0,0) – (0,1,0) – (1,1,0)` of four occupied nodes.  The move
drawn sends the robot on the inner node `(0,0,0)` to the other inner node `(0,1,0)`.  The automorphism
`(x, y, z) ↦ (z, 1−y, x)` reverses the path and fixes the configuration, so a robot on `(0,1,0)`
sees exactly what a robot on `(0,0,0)` sees and moves to `(0,0,0)`.  With robots on both inner
nodes, neither inner node becomes empty and the configuration stays in class 4.4.

**Counterexample (five robots).**  Start (class 4.3, a star with centre `(1,0,0)`; not in `U_H`):

| robot (order) | r0 | r1 | r2 | r3 | r4 |
|---|---|---|---|---|---|
| start | (0,0,0) | (0,0,0) | (1,0,0) | (1,1,0) | (1,0,1) |

The order r0, r1, r2, r3, r4 is repeated every epoch.

* Round 1, r0, class 4.3: a leaf moves away from the centre; `(0,0,0)` holds two robots and stays
  occupied.  The frame sends r0 to `(0,1,0)`, giving class 5.2.
* Round 2, r1, class 5.2: r1 moves from `(0,0,0)` to `(1,0,0)`.  The occupied nodes are now the
  path `(0,1,0) – (1,1,0) – (1,0,0) – (1,0,1)` (class 4.4), with inner nodes `(1,1,0)` (r3) and
  `(1,0,0)` (r1, r2).
* From then on the ends r0 and r4 never move, and each robot on an inner node moves to the other
  inner node when it is activated:
  * rounds 3–4: r2 to `(1,1,0)`, r3 to `(1,0,0)`;
  * rounds 7–9: r1 to `(1,1,0)`, r2 to `(1,0,0)`, r3 to `(1,1,0)`;
  * rounds 12–14: as rounds 2–4.
* The positions after round 12 are those after round 2, and r2 moves next in both, so the
  execution repeats with a period of 10 rounds (two epochs) and never gathers.

An exhaustive search over every start, every order and every choice (robots labelled by their
place in the order) finds no such cycle with 3 or 4 robots on `Q_3`, and finds this one with 5.
Random starts on `Q_3`, `Q_4`, `Q_5` fail in 40–70 % of the runs, all of them in class 4.4.

**A one-move fix.**  In class 4.4, let a robot on an inner node move to **its own end** of the path
(`(0,0,0) → (0,0,1)`, and symmetrically `(0,1,0) → (1,1,0)`).  The ends do not move in class 4.4,
so no robot comes back.  Once an inner node is empty the configuration is in class 3.1, exactly as
with the printed move, so the transition graph of Figure 6 is unchanged.  With this move:

| check (every start outside `U_H`, every order, every choice) | result |
|---|---|
| `Q_3`, up to 6 robots (740 144 states) | gathers; at most 22 rounds, 4 epochs |
| `Q_4`, 5 robots (2 907 296 states) | gathers; at most 23 rounds, 5 epochs |
| `Q_5`, 4 robots (2 674 912 states) | gathers; at most 21 rounds, 6 epochs |
| random starts, `Q_4`, `Q_5`, `Q_6`, up to 30 robots (4150 runs) | gathers; at most 9, 13, 14 epochs |

So we see no reason to doubt Theorem 4.  The counterexample concerns only the move printed for
class 4.4.

## 2. A full sub-cube `Q_3` when `d ≥ 4`

For `d ≥ 4`, a configuration that fills a sub-cube `Q_3` has `b = 3`, so A_H applies Task T1 to
it.  It is not in `U_H`, which contains only the full `Q_d`.  Figure 6 has no class with eight
occupied nodes, so T1 prescribes no move and the robots never gather.  In our simulation we
applied the move of Task T8 instead (a robot with an unoccupied neighbour moves to it, so `b`
becomes 4); Tasks T5.i and T5.ii then bring `b` back to 3, and every run gathered.  Stating this
case in the precondition of T8 (`b ≥ 3` and `Q_b` full, `b < d`) would close the gap.

## Further findings (13 November 2026, from the Lean proof of the corrected algorithm)

Found while formalising `A_H` with the class 4.4 fix (`MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeAH*.lean`;
scripts in `search/hypercube-ah/`). None of them refutes Theorem 4; each is a step the printed proof does not cover.

1. **Class 2.1 (two adjacent occupied nodes) and the round-robin order.** Every robot's only move is onto the
   other node, so whether the robots gather depends on how many robots are on each node and on the round-robin
   order: if the order lists all robots of one node before all robots of the other, they gather within the
   epoch; otherwise the run repeats every two epochs (example: one robot on one node, two on the other, order
   second-node, first-node, second-node). The proof of Theorem 4 does not discuss this. It is harmless: every
   entry into class 2.1 from an admitted start comes from class 2.2 or 3.3 and has at most two blocks
   (exhaustive on `Q_3` with up to 7 robots, `Q_4` up to 5, `Q_5` with 3; proved in Lean on every `Q_d`,
   `gathers_of_P2_d`), and class 2.1 cannot be entered from T2–T8.
2. **A full sub-cube is reached during a run**, not only at the start. Smallest case: 10 robots on `Q_4`, the
   side `x₀ = 1` full (8 nodes) and two nodes `0000`, `0110` on the other side; both robots cross by T2 onto
   occupied nodes and leave a full `Q_3`. Figure 6 has no class for a full `Q_3` inside a larger cube, so the
   printed algorithm is undefined there; the proof of Theorem 4 assumes the dimension `b` of the bounding
   sub-cube never increases after the start and that H3 holds throughout, which holds only for the current
   `b`. Read as Task T8, the run recovers (T8, then T5, then `b = 3` with 7 nodes).
3. **Task T7 is never taken.** T7 requires `L1` empty; then every free coordinate splits the occupied nodes
   evenly, the T6 test can fail only if the set is closed under every free flip, i.e. is the full `Q_b`,
   which T7 excludes. Proved in Lean (`HypercubeAHNoT7.lean`); Lemma 10 is about a task that never runs.
4. **"Three epochs" per dimension** counts T5.i–T5.iii only; with T2–T4 the simulation needs up to 4.7 epochs
   per dimension at `b = 4`. The `O(d)` bound is unaffected.

Status of the Lean proof on 13 November 2026: once `b ≤ 3`, every round-robin run on every `Q_d` gathers
within 10 epochs (`gather_T1_d`); the phase `b ≥ 4` (T2–T8) is tested by simulation and not yet proved, so
the survey rows 19 and 22 are still stated only.
