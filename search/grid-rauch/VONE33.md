# V^one_33 (Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021): rule table and exact checks

Row: `Claims.exploration_luminous.obligation_Rauch2021Chirality_grid_fsync_perpetual_0`, model
`model_grid_fsync_perpetual` (egocentric grid engine `Assemble/GridEgo.lean`). This directory
covers the simulation phase only. There is no Lean here.

## 0. Summary

* **Rule source.** The paper's rule figures (Figs. 4, 7, 8, 10, 13, 14) leave out one rule and
  two colour changes. The authors' animation (Zenodo 10.5281/zenodo.4640462, file
  `range-1_3-robots_3-colors.html`, JS object `var algorithm`) contains the complete algorithm:
  28 concrete rules. The table below gives all 28, each matched to the figure it comes from.
  `vone33.RULES_RAW` holds the same 28 rules, in the same order, as the animation;
  `replay_animation.py` checks this mechanically.
* **Animation replay.** The animation records 20 runs of 300 rounds each, on grids 3x3, 3x4,
  4x3, 4x4 and 7x7 from several starts. All 6000 recorded transitions are among the successors
  our simulator allows: 0 mismatches.
* **Large grids.** V^one_33 explores perpetually on **every grid with 3 ≤ a, b ≤ 32** from the
  designated start, in the model's semantics: all 8 frames per robot per round, adversarial
  choice at symmetric views, and the exact cycle criterion.
  * It also does so from **every** placement of the paper's start pattern F-L-L (4 orientations,
    all translations): exactly on 3..16 x 3..16, and with the exact layered check on
    3..24 x 3..24.
  * In all these runs no tower ever forms and no two robots swap along an edge: the runs are
    exclusive.
* **Small grids.** V^one_33 fails on every grid with min(a, b) ≤ 2 except 1x3 and 3x1. Those
  grids are outside the paper's assumption of at least 3 lines and 3 columns. Two small rule
  sets handle them, each with 3 robots and colours {L, F, X}; the program branches on (a, b):
  * TRAIN for min(a, b) = 2;
  * PATH for min(a, b) = 1, which uses a tower.

  Both are checked exactly on every grid with min(a, b) ≤ 2 and the other side up to 64.
* **Period** (rounds, recurrent part, every adversary): `P(a,b) = 8(a-1)(b-1) - 2[a=3] - 2[b=3]`.
  This was checked against the computed period on 3..32 x 3..32 (designated start) and
  3..24 x 3..24 (all paper starts).
* **Mutation tests.** The checker catches 8 out of 8 mutations of V^one_33 and 6 out of 6
  mutations of the small-grid rules.

## 1. The model as simulated (checked against `Assemble/GridEgo.lean`, `Assemble/GraphRobots/Grid.lean`, `Survey/ExplorationLuminous/Models.lean`)

* **Grid.** Grid `a x b`, nodes `(x, y)` with `0 ≤ x < a` (rows, growing downwards) and
  `0 ≤ y < b` (columns). Every `a, b ≥ 1` is admitted.
* **Axes.** `axes_grid_fsync_perpetual`: FSYNC; `visibility := .phi1`; `chirality := .none`;
  `exclusivity := .towers`; `multiplicity := .strong`; `start := .designated`; `crashes := 0`.
  The `true` flag of the model gives per-robot start lights. `EgoAlgorithm.Admissible` requires
  `states = 1`, so the light is the only memory.
* **View** (`egoView`). The robot sees its own node and its up to 4 neighbours. A missing
  neighbour is a wall. Each cell shows the multiset of colours on it, and the own node shows the
  robot itself too.
* **Rule cells in the simulator.**
  * Each neighbour cell is `W` (wall), `.` (empty), a single colour, or `T…` (a tower). No rule
    matches a tower cell.
  * The centre is the own colour when the robot is alone, and `c|multiset` when it is in a tower.
* **Frames** (`GFrame`). Each robot gets one of the 8 symmetries of the square in each round,
  independently. The robot computes in its local frame, and its move is mapped back through
  `bwd`.
* **Outcome set of a robot with global view V.** It is
  `{ g(d) : g ∈ D4, g(R.view) = V, d ∈ R.dirs }` for the unique rule R that matches V up to
  symmetry; `build_table` checks that no two rules match one view. When no rule matches, the
  robot stays idle and keeps its colour.
  * A deterministic program on local views produces exactly this set as the frame ranges over
    D4: through frame f the outcome is `f⁻¹(T(f V))`, and the union over f is the orbit of one
    image under the stabiliser of V.
  * So the simulator branches over all images that match. This is how the paper's "ambiguous"
    rules T1 and I3 become adversary choices.
* **Successors.** The successors of a configuration are the product of the outcome sets of the
  three robots. A move to a missing node would leave the robot in place (`move` in `egoSystem`);
  the checker flags any such move, and none occurs.
* **Perpetual exploration, exact criterion.** Let G be the reachable state graph from the start
  (a state is the sorted multiset of (x, y, colour)). For every node v, the states with no robot
  on v must induce **no cycle**: no self-loop and no SCC with more than one state. This is
  equivalent to "every infinite run has a robot on v infinitely often", because a run is any
  infinite path of G and every state has a successor.

## 2. The rule table (`vone33.py: RULES_RAW`)

* **Views** are written `(centre; up, left, down, right)` in the drawing's orientation, as in the
  animation: `W` = wall, `.` = empty, a letter = one robot of that colour.
* **Actions** are given as (move, new colour), with move ∈ {idle, up, left, down, right}.
* **Hatched node.** A hatched node in a figure ("wall or empty") expands into two concrete rules
  (`…w` = wall variant).
* **Symmetric images.** Every rule also applies to all 8 of its symmetric images, with the move
  transformed the same way.

| # | name | figure | view (centre; up, left, down, right) | action |
|---|---|---|---|---|
| 1 | M1w | Fig. 4 left, N hatched → wall | L; W, ., ., F | left, L |
| 2 | M1 | Fig. 4 left, N hatched → empty | L; ., ., ., F | left, L |
| 3 | M2w | Fig. 4 right, E hatched → wall | F; ., L, ., W | left, F |
| 4 | M2 | Fig. 4 right, E hatched → empty | F; ., L, ., . | left, F |
| 5 | U5 | Fig. 8 row 2 #1 | L; ., W, L, F | up, F |
| 6 | U6 | Fig. 8 row 2 #2 | L; L, W, ., . | idle, X |
| 7 | U7 | Fig. 8 row 2 #3 | F; ., W, F, . | right, L |
| 8 | U8 | Fig. 8 row 2 #4 | F; F, W, X, . | up, X |
| 9 | U1w | Fig. 8 row 1 #1, S hatched → wall | X; F, W, W, . | up, X |
| 10 | U1 | Fig. 8 row 1 #1, S hatched → empty | X; F, W, ., . | up, X |
| 11 | U2 | Fig. 8 row 1 #2 | X; ., W, X, L | right, F |
| 12 | U3 | Fig. 8 row 1 #3 | X; X, W, ., . | idle, L |
| 13 | U4 | Fig. 8 row 1 #4 | L; ., X, ., . | right, L |
| 14 | T1 | Fig. 7 row 1 #1 (**ambiguous**) | L; ., F, ., W | up **or** down, X |
| 15 | T2w | Fig. 7 row 1 #2, N hatched → wall | F; W, ., X, W | left, F |
| 16 | T2 | Fig. 7 row 1 #2, N hatched → empty | F; ., ., X, W | left, F |
| 17 | T3 | Fig. 7 row 2 #1 | X; ., F, ., W | left, F |
| 18 | T4 | Fig. 7 row 2 #2 | F; ., ., ., X | left, L |
| 19 | C1 | Fig. 10 #1 | F; W, W, F, . | right, F |
| 20 | C2 | Fig. 10 #2 | X; W, W, X, F | idle, **L** (colour not printed in Fig. 10; see §3) |
| 21 | C3 | Fig. 10 #3 | F; L, W, F, . | right, F |
| 22 | C4 | Fig. 10 #4 | L; W, W, F, . | idle, **X** (colour not printed in Fig. 10; see §3) |
| 23 | U9 | **not printed as a rule**; it is applied in Fig. 12, round 1 | L; X, W, ., F | down, F |
| 24 | I1 | Fig. 13 #1 | L; ., L, ., . | right, L |
| 25 | I2 | Fig. 13 #2 | L; ., F, ., L | right, L |
| 26 | I3 | Fig. 13 #3 (**ambiguous**) | L; ., L, ., W | up **or** down, L |
| 27 | I4 | Fig. 13 #4 | L; W, F, ., L | idle, F |
| 28 | G1 | Fig. 14 (grids with 3 lines or columns) | F; ., ., ., F | idle, L |

* **Robots with no matching rule stay idle and keep their colour.** That covers:
  * every isolated robot, which is the landmark between visits;
  * the corner views `L; L,W,W,.` and `X; L,W,W,.` in the journey (Fig. 11 round 4, and the
    corner landmark while the pair passes);
  * in transients from starts along a wall, `F; .,.,L,W` and `F; .,L,W,W`.

  These are the only views with no rule that touch another robot, over all starts on
  8x8 and 9x7. They are the intended idles of the figures.
* **Roles** (paper §4). L is the leader, F the follower, X the landmark. Initial pattern: three
  robots in a line, F then L then L (the paper's "LLR/LLF"). The train moves in the direction
  F → L → L (rules I1, I2, M2), the front L turns sideways at the wall (I3), and the run joins
  the journey (Fig. 13).

## 3. Discrepancies with the paper

1. **Fig. 10 omits two colour changes.**
   * The second and fourth rules (C2: X in a corner seeing X and F; C4: L in a corner seeing F)
     are drawn without a colour label, which would mean "keep the colour". The sequence of
     Fig. 11 shows them changing colour: round 3 has "L" next to the corner X, and round 5 has
     "X" next to the corner L. The animation agrees (C2 → L, C4 → X).
   * With the colours kept as drawn, the algorithm is wrong: the mutations `C4:0:L` and
     `drop C2` fail already on 3x3 and 3x4 (`mutation_tests.log`).
2. **One rule is missing from the figures.** U9 (`L; X, W, ., F → down, F`: L next to a wall,
   with the X landmark on one side and F on the other, steps away from X and turns F) appears in
   no rule figure. It is the move of the L in round 1 of Fig. 12 ("first up and turn after the
   corner turn"), and it is in the animation. Without it the algorithm fails (`drop U9` fails on
   3x3 and 3x4, and towers appear).
3. **"Rotated by a clockwise angle of π"** (Fig. 11 caption and text). In the simulation each
   corner turn makes the traversed lines perpendicular to the previous ones, a quarter turn.
   The corners are met in the cyclic order (0,0) → (a−1,0) → (a−1,b−1) → (0,b−1) → (0,0); see
   §6. This is a wording issue only. The rules are as in the animation.
4. **Grids with fewer than 3 lines or columns.**
   * Outside the paper's scope ("at least n lines and n columns").
   * V^one_33 fails on 1x4 … 1x10, 2x3 … 2x10 and their transposes. It passes on 1x3 and 3x1,
     where the robots fill the line. See `vone33_on_thin_grids.log`: the start does not fit on
     1x1, 1x2 and 2x2.
   * On 2xn towers appear and the robots get stuck (e.g. 2x5: cycle with `L@(0,2) F@(1,3)
     L@(1,3)`).
5. **No error found in the algorithm itself.** The paper's Theorem 2 rests on a simulation tool
   on 3..4 x 3..4 plus an argument. Our exact check confirms the claim on all 3 ≤ a, b ≤ 32.
   This is evidence for the infinite family, not a proof of it.

## 4. Checker commands and their outputs

All commands are run from `search/grid-rauch/` with `P=../../.venv/bin/python`. `run_all.sh`
regenerates every log: about 2.5 CPU-minutes on one core, plus the replay when
`ANIM=<animation html>` is set.

| command | what | result |
|---|---|---|
| `$P -I replay_animation.py range-1_3-robots_3-colors.html` | rules identical to animation; replay of its 20 recorded runs | `rules … identical … True`; `transitions checked: 6000 mismatches: 0` (`replay_animation.log`) |
| `$P vone33.py check 3 16 3 16 --verbose` | exact check, union of **all** starts with the F-L-L pattern (4 orientations × all translations) | 196/196 OK, towers=0, swaps=0, wallMoves=0 (`check_3_16_allstarts.log`) |
| `$P vone33.py check 3 16 3 16 --start=designated` | exact, designated start F(1,0) L(1,1) L(1,2) | 196/196 OK (`check_3_16_designated.log`) |
| `$P vone33.py check 3 16 3 16 --start=corner` | exact, start on the journey L(0,0) L(0,1) F(1,1) | 196/196 OK (`check_3_16_corner.log`) |
| `$P fastcheck.py 3 16 3 16 --compare` (also `--start=all`) | layered (fast) check vs exact check | 196/196 OK, fast = exact on every grid, period = formula (`fastcheck_*_3_16_compare.log`) |
| `$P fastcheck.py 3 32 3 32` / `--start=corner` | layered exact check, designated / journey start | 900/900 OK each, towers=0, swaps=0, period = formula everywhere |
| `$P fastcheck.py 3 24 3 24 --start=all` | layered exact check, all paper starts | 484/484 OK, period = formula |
| `$P period.py 3 16 3 16` | recurrent SCCs: graded? period, branching | every SCC graded, width ≤ 2, branching states per period = 2(a+b)−8 for a, b ≥ 4 (`period_3_16.log`) |
| `$P thin.py 1 64` | small-grid rule sets, exact | 252/252 grids OK (`thin_1_64.log`) |
| mutation tests (in `run_all.sh`) | 8 mutants of V^one_33, 6 of the small-grid sets | all caught (`mutation_tests.log`) |

* **Layered check** (`fastcheck.py`). It is exact when every recurrent SCC is graded:
  * every edge goes from BFS layer i to i+1, and only the last layer goes back to the reference
    state; non-graded graphs are reported, not passed;
  * a bitmask recurrence over one period then gives the set of nodes that some one-period walk
    avoids;
  * on 3..16 it agrees with the Tarjan-based exact check on every grid, and on mutated rule
    sets as well.
* **Ambiguity is exercised.** The checker follows both adversary choices at every T1 (the X steps
  to either side of the line). These are the 2(a+b)−8 branching states of the recurrent part.
  I3 branches in the transient only.

## 5. Small grids (min(a, b) ≤ 2): separate rule sets (`thin.py`)

The program receives (a, b) and dispatches:

* min(a, b) ≥ 3: V^one_33;
* min(a, b) = 2: TRAIN;
* min(a, b) = 1: PATH.

Both sets use 3 robots and the colours L, F, X. Views and moves follow the conventions of §2,
with every symmetric image applied.

* **TRAIN** (2 x n and n x 2, n ≥ 2). Every node of such a grid lies on its boundary cycle of
  length 2n. Three robots X, F, L move in a row along this cycle: L leads, F follows L, X follows
  F, one step per round. The period is 2n. There are no towers and no ambiguity.
  * Start: X(1,0), F(0,0), L(0,1), transposed for n x 2.

  | name | view (centre; up, left, down, right) | action |
  |---|---|---|
  | TL1 | L; W, F, ., . | right, L (straight on along a side) |
  | TL2 | L; W, F, ., W | down, L (round a corner: the only free neighbour) |
  | TF1 | F; W, X, ., L | right, F |
  | TF2 | F; W, X, L, W | down, F (corner) |
  | TX1 | X; W, ., ., F | right, X |
  | TX2 | X; W, W, ., F | right, X (corner) |

* **PATH** (1 x n and n x 1).
  * A landmark X sits on node 0 for ever: no rule has a lone X at the centre.
  * The pair L (ahead), F (behind) bounces between node 1 and node n−1.
  * To turn, L facing a wall or the landmark stops and turns X. F steps onto it, which forms the
    tower {F, X}. Then the X of the tower leaves to the free side and turns L, while F stays.
  * The period is 2(n−1) for n ≥ 3. There are 2 tower configurations per period; towers are
    allowed by the model.
  * Starts:
    * n ≥ 3: X(0,0), F(0,1), L(0,2);
    * 1x2: X(0,0) with the tower F, L on (0,1), a static cover;
    * 1x1: all three on (0,0), a static cover.

    No rule applies in the static starts.

  | name | view (centre; up, left, down, right) | action |
  |---|---|---|
  | B1 | L; W, F, W, . | right, L |
  | B2 | L; W, F, W, W-or-X | idle, X |
  | B3 | F; W, (. or W or X), W, L | right, F |
  | B4 | X in tower {F,X}; W, W-or-X, W, . | right, L |

* **Result.** All 252 grids with min(a, b) ∈ {1, 2} and max(a, b) ≤ 64 pass the exact check
  (`thin_1_64.log`).
  * PATH has towers: 2 per period on n ≥ 3, and the static tower of the 1x1 and 1x2 starts.
    TRAIN has no towers. Neither has swaps or moves into a wall.
  * The no-rule views (the F in the tower, the landmark) are intended idles.
* **Mutation tests.** Changing TL2, TX1, TF1, B2, B4 or B3 makes the check fail on 10 to 14 of
  the 14 grids tested (2 ≤ n ≤ 8, both orientations). The grids that still pass are:
  * 2x2 for TX1 and TF1, which have no mid-side view there;
  * 1x2 and 2x1, the static covers;
  * 1x3 and 3x1 for B2 and B3, where the mutants still cover the three nodes.

## 6. Structure of the run on grids with a, b ≥ 3 (for the Lean proof)

**Recurrent part.**
* From the designated start, the reachable graph reaches its recurrent part after b − 2 rounds
  (`firstRecurrentAt`).
* From the start `L(0,0), L(0,1), F(1,1)` (`vone33.corner_start`, the configuration of Fig. 11
  round 1 up to symmetry), the reachable graph **is** the recurrent part, with no transient.
  This was checked on 3..16 x 3..16, and that start passes on 3..32 x 3..32. It is the natural
  designated start for a Lean proof.
* The recurrent part is one SCC for a ≥ 4. For a = 3 from the designated start there are two
  mirror-image SCCs, because I3 chooses the side.
* Each SCC is **graded** with width ≤ 2: whatever the adversary does, the run returns to the
  reference configuration after exactly P rounds. The adversary's only freedom is the side of
  each T1 step (2(a+b)−8 binary "diamonds" per period for a, b ≥ 4), and each diamond closes
  again after 2 rounds.

**Period** (verified 3..32 x 3..32):

```
P(a,b) = 8(a−1)(b−1) − 2·[a = 3] − 2·[b = 3]
```

| a \ b | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|
| 3 | 28 | 46 | 62 | 78 | 94 | 110 | 126 | 142 |
| 4 | 46 | 72 | 96 | 120 | 144 | 168 | 192 | 216 |
| 5 | 62 | 96 | 128 | 160 | 192 | 224 | 256 | 288 |
| 6 | 78 | 120 | 160 | 200 | 240 | 280 | 320 | 360 |
| 7 | 94 | 144 | 192 | 240 | 288 | 336 | 384 | 432 |
| 8 | 110 | 168 | 224 | 280 | 336 | 392 | 448 | 504 |
| 9 | 126 | 192 | 256 | 320 | 384 | 448 | 512 | 576 |
| 10 | 142 | 216 | 288 | 360 | 432 | 504 | 576 | 648 |

**Phases.** One period consists of four *sweeps*, one between consecutive corner turns. Each
sweep is the same macro, rotated by a quarter turn:

* **Corner configurations.** The corner turn happens at the round where rule C4 fires. The
  configuration just before C4 is the corner L with the two F's on the next side:
  * `L(0,0) F(0,1) F(0,2)`;
  * then `L(a−1,0) F(a−2,0) F(a−3,0)`;
  * then `L(a−1,b−1) F(a−1,b−2) F(a−1,b−3)`;
  * then `L(0,b−1) F(1,b−1) F(2,b−1)`.

  These are images of one another under the quarter-turn (orientation-preserving) maps of the
  rectangle's corners; for a square grid they are images under the grid's rotation.
* **Sweep length.** The sweep that starts at corner (0,0) traverses the rows (lines of length
  ℓ = b, m = a lines), the next one the columns (ℓ = a, m = b), and so on. A sweep over m lines
  of length ℓ lasts

  ```
  G(ℓ, m) = 2(ℓ·m − 2ℓ + 1) − [ℓ = 3] = 2ℓ(m − 2) + 2 − [ℓ = 3]
  ```

  rounds, and `P = 2·(G(b,a) + G(a,b))`. Both are verified on 3..16 x 3..16 with deterministic
  and random adversaries. The −1 for ℓ = 3 comes from rule G1 (Fig. 14/15).
* **Inside a sweep.** Each line costs 2ℓ rounds: L and F travel the line (M1/M2), turn around at
  the far wall (T1 → T2 + U1 → T3 + T4, 3 rounds; Fig. 6/7), travel back (M1/M2), and do the
  "up and turn" at the landmark (U5 + U6 → U1 + U7 + U8 → U2 + U3 + U4, 3 rounds; Fig. 9),
  which moves the landmark one line forward.
  * The first line after a corner uses U9 (landmark coloured X, Fig. 12) in place of U5/U6.
  * The last line merges with the next corner turn: U5,U6 → C1,U1,U8 → C2,T2,U3 → U5 →
    C3,C4,U7 (Fig. 11).
  * One period from the journey start on 5x6 is in `trace_5x6_corner.log`: 160 rounds, events
    only, straight rounds compressed.
* **Coverage.** A single sweep does **not** visit every node: e.g. on 6x7 the row sweep misses
  parts of rows 0 and a−1, and the column sweep misses parts of columns 0 and b−1. Coverage holds
  per period: the layered check shows that every one-period walk from the reference
  configuration visits every node. A Lean proof should therefore argue over a full period (four
  sweeps), or over two sweeps plus the corner phases.

**Towers and exclusivity.**
* V^one_33 never forms a tower and never swaps two robots along an edge, in any checked run:
  all paper starts on 3..24, and the designated and journey starts on 3..32.
* The small-grid PATH set forms towers on purpose (2 per period). TRAIN does not.

## 7. Files

* `vone33.py`: rules, engine (frames, ambiguity, towers), exact checker; `check` mode with
  `--start=all|designated|corner`, `--mutate=NAME:DIR[:COLOUR]`, `--drop=NAME`.
* `fastcheck.py`: layered exact check for large grids, with `--compare` against the exact
  checker.
* `period.py`: SCC structure, grading, period.
* `trace.py`: compressed event trace of one run.
* `thin.py`: TRAIN and PATH rule sets, their check (`thin.py 1 64`) and their mutation tests
  (`thin.py --mutate`).
* `replay_animation.py`: replays the authors' recorded runs and compares the rules.
* `run_all.sh` and the `*.log` files it writes.

**Animation file.** The `.html` was downloaded from Zenodo record 4640463
(sha256 `1e5c84cb…f73b0`). It is not stored here.

## 8. The thin grids in the Lean program: THIN2 (12 Nov 2026)

The Lean program (`Survey/ExplorationLuminous/GridRauch*.lean`) does not use TRAIN and PATH (§5):
PATH's rule B4 needs a robot in a tower to know its own colour, but the engine shows a robot
only the multiset of colours on its node; and the designated start's colours cannot depend on
`(a, b)` (`startLights : Fin robots → Fin c`), so they must be `L, L, F` on every grid, as for
V^one_33.  It uses one rule set for every grid with `min(a, b) ≤ 2` (`thin3.py`, written during
the Lean phase): a leader `F` followed by a tower of two `L`s; the leader goes straight on, turns
at a corner, or steps back over the tower at the end of a path; the tower steps onto the leader's
node.  Starts: tower on (0,0), leader on (0,1) (on (1,0) when `b = 1`; all three on (0,0) for
1×1).  Checked exactly (`perpetual_check` of `vone33.py`, all 8 frames): every grid with
`min(a, b) ≤ 2` and the other side up to 64, both orientations, 0 failures (`thin3.log`); a
mutated rule (R2) fails on 126 grids.
