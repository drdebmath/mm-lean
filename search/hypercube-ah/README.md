# Algorithm A_H of [Cicerone2025Gathering] (hypercubes, round robin) — simulation, 12 Nov 2026

Semantics of `Assemble/ObliviousHypercubeGathering.lean`: one robot per round, an order fixed by
the adversary and repeated every epoch; a robot sees which nodes are occupied (multiplicity
`none`); every choice the source leaves open ("any robot", "an arbitrary neighbour", which of the
symmetric robots) is the adversary's.  Task T1 (`b ≤ 3`) is Figure 6, read off the figure at
600 dpi (`sim.py`, table `T1`: one representative per class and its move; a robot may move when an
automorphism of `Q_d` maps the configuration to the representative and its node to the move's
source).  T2–T8 follow §5.2 (`Cube._moves`).

* `sim.py d trials seed kmax` — random starts outside `U_H`, random orders and choices.
* `classify2.py d trials kmax seed` — the same, failures grouped by the final task
  (`SOURCE=1` for the table as printed).
* `exhaust.py k fix|source [d]` — **exhaustive**: every tuple of start positions of `k` robots
  labelled by their place in the order (so every start and every order), every adversary choice;
  reports a reachable cycle of non-gathered states, or the longest path.

## Finding: Figure 6 class 4.4 loops

Class 4.4 is the path `a – u – v – b` of four occupied nodes (in the figure
`BBL – FBL – FTL – FTR`).  The printed move sends a robot on an inner node to the **other inner
node**.  The two inner nodes are exchanged by an automorphism of `Q_3` fixing the configuration
(the reversal of the path), so robots on both inner nodes move, and with robots on both the
configuration stays 4.4 for ever: order `u₁, v₁, u₂, v₂, …`, each robot swaps every epoch.

* `exhaust.py 5 source`: a cycle with **five** robots from the admitted start 4.3 (star `K_{1,3}` with centre `(1,0,0)`,
  positions `(0,0,1,3,5)`, two robots on the leaf `(0,0,0)`): one move to 5.2, one to 4.4 with three robots
  on the two inner nodes, then the swap for ever.  With 3 or 4 robots there is no cycle.
* Random (`classify2.py`, `SOURCE=1`): on `Q_3`, `Q_4`, `Q_5` 40–70 % of random starts fail, and
  **every** failure ends in class 4.4; T2–T8 never fail.

**Fix** (`FIX_44`, the default): in class 4.4 a robot on an inner node moves to **its end** of the
path (`u → a`); ends never move in 4.4, so nothing comes back.  The transition graph of Figure 6 is
unchanged (4.4 → 3.1, self-loop on a tower).

| check | result |
|---|---|
| `exhaust.py 3..6 fix` (`Q_3`, up to 6 robots, 740 144 states) | no cycle; ≤ 22 rounds, ≤ 4 epochs |
| `exhaust.py 5 fix 4` (`Q_4`, 5 robots, 2 907 296 states) | no cycle; ≤ 23 rounds, ≤ 5 epochs |
| `exhaust.py 4 fix 5` (`Q_5`, 4 robots, 2 674 912 states) | no cycle; ≤ 21 rounds, ≤ 6 epochs |
| `classify2.py` fix, `Q_4` 3000 / `Q_5` 1000 / `Q_6` 150 random starts (≤ 30 robots) | 0 failures; worst 9 / 13 / 14 epochs |

Second gap (not a failure in the simulation): for `d ≥ 4` a configuration filling a sub-cube `Q_3`
has `b = 3` and is admitted (`U_H` has only the full `Q_d`), but Figure 6 has no class with eight
occupied nodes.  The simulation reads it as T8 (a robot moves out of `Q_b`), after which T5.i /
T5.ii bring `b` back.

## Added 13 Nov 2026

* `entries21.py` — every entry into class 2.1 (two adjacent occupied nodes) under every start, round-robin order and adversary choice: on `Q_3` (up to 7 robots), `Q_4` (up to 5) and `Q_5` (3) every entry has at most two blocks, so the robots gather; entries come from classes 2.2 and 3.3 only.
* `transport.py` — when `b ≤ 3`, the moves on `Q_d` are the `Q_3` moves inside a 3-dimensional sub-cube containing the occupied set (all 2162 cases of `Q_4`, 1820 cases of `Q_5`).
* `sim.py` run directly now uses the corrected class 4.4 move; `SOURCE=1` gives the printed one.
* `tasks.py` — the source's Lemmas 3–11 (which task follows which, Table 1; the full `Q_b` is never created; no cycle at constant `b`): exhaustive on `Q_4` with 3–5 robots and `Q_5` with 3, random on `Q_4` up to 24 robots; no counterexample; T7 never reached (untested); at most 4.7 epochs per dimension at `b = 4`.
* `lemma3.py` — T7 is never taken (when `L1` is empty the move is T6 or T8; proved in Lean, `HypercubeAHNoT7.lean`); four precise forms of the source's Lemma 3 hold on every move tested (`Q_4` exhaustive with 3–5 robots, random on `Q_4`, `Q_5`). **Finding:** a full sub-cube `Q_{b−1}` is reached during runs from admitted starts (10 robots on `Q_4`: one side full, two nodes `0000`, `0110` on the other), a case Figure 6 has no class for; read as T8, the run recovers.
* `t2epoch.py` — `T2_epoch` (from a T2 round with cut `c`, within `k` rounds `b` drops or T5 begins, staying in T2 with cut `c` meanwhile): 39,741 T2 rounds in random runs on `Q_4`, `Q_5`, no failure; not proved.
