# Grids, FSYNC, terminating, chirality, φ = 1: do two robots need three colours?

Rows concerned (generated, `MobilityMatters/Formalization/Claims.lean`, section
`grid_fsync_stop_chirality`), both over `model_grid_fsync_stop_chirality`:

* `Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1`
  (colours: at least 3, for two robots);
* `Claims.exploration_luminous.obligation_optimal_colours_grid_fsync_stop_chirality`
  ("three for two robots").

Files of this report: this file; `search/grid-two-colour-lower/` (`v2.py` the table and the
starts, `tsim.py` the simulator, `check_phases.py` and `model_check.py` the checks,
`interface.lean` the Lean interface, `term_search.c` the search that completed the table).
Written 10 Nov 2026, in two sessions (the first was cut off; Sections 0 and 1 keep what it
established, everything else is from the second).

## 0. Verdict

**The claim is false in the model. Both rows are refuted** (outcome (b) of the brief).

* There is a rule table with **two robots and two colours** (37 views, Section 4.1) and a start
  for every grid (Section 4.2) that explores **every admitted grid** and stops, for every
  admissible scheduler. So no lower bound "two robots need three colours" holds in
  `model_grid_fsync_stop_chirality`, and the survey's "three, for two robots" is false there:
  two colours suffice for two robots.
* The proof for all sizes is in Section 4 (complete on paper: every round is read off the table;
  the only induction is on the column of the pair). Every one-round statement of the proof was
  also evaluated by machine on small sizes, in Python and with the Lean definitions themselves
  (Section 6).
* The Lean interface (Section 5) is typechecked: the rule, the frame independence (by the
  kernel), the link to the model's `runC` and `SolvesC`, and the three row terms are **proved**
  in `search/grid-two-colour-lower/interface.lean`; what is left for the port is the list of
  one-round equations and tours of Section 4, stated there with their final signatures.
* Who is at fault: **the survey and its two sources**, not the model. The bound comes from
  Table 1 of [Nagahama2022Grid], which imports Theorem 3 of [Bramas2023Chirality]; the proof
  of that theorem has a gap (already found for the perpetual variant, whose row is refuted in
  `GeneratedGridPerpetualRefute.lean`), and the gap is exactly the behaviour used here: the two
  robots split on a wall, walk to the two corners and come back.
* Not proved in Lean yet (design only). Confidence that the statement "two robots with two
  colours explore every admitted grid and stop in this model" is true: **high** (about 97%);
  the residual risk is a slip in the paper proof for sizes beyond the ones checked by machine,
  which the port would expose.

## 1. The model and the exact statements

### 1.1 The model `model_grid_fsync_stop_chirality`

`Survey/ExplorationLuminous/Models.lean`:
`model_grid_fsync_stop_chirality := Assemble.LuminousGridVariants.assembleChirality`. Unfolded
(`Assemble/LuminousGrid.lean`, `Assemble/LuminousGridVariants.lean`):

* **Instances** `GridWorld = {(m, n) // (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)}`: every grid with
  both sides at least 2, except the 2 × 2 grid. `admits` is the default `True`: every algorithm
  admits every grid.
* **Algorithms** `GridAlgo`: `robots ≥ 1`, `colours ≥ 1`, a rule
  `GView colours → Fin colours × Move` and a designated start `start : ∀ m n, GConfig colours
  robots` (any function of `m` and `n`; towers allowed; `SolvesC` asks that it be on the grid).
* **View** (`viewR`): the robot's own colour, the content of its own node (the number of robots
  of each colour, itself included), and the canonical copy `canonR` of the contents of the four
  neighbours (a wall, or the count per colour) — the least copy under the **four rotations**
  `rots`. No reflection: this is the common chirality.
* **Scheduler** (`AdmissibleC`): in every round, for every robot, a rotation that realises the
  canonical view; the move of the rule is read through it. The scheduler has a choice only when
  the neighbourhood has a rotational symmetry.
* **Round** (`stepC`, `moveG`): FSYNC; a move into a wall leaves the robot where it is, with its
  new colour.
* **Goal** (`SolvesC alg m n`): the start is on the grid and, for every admissible scheduler,
  there is a round `T` after which the configuration never changes, and every node is occupied
  at some round `≤ T`.
* **Measures**: `agents alg = alg.robots`, `colours alg = alg.colours`.

Directions in Lean (`nbrPos`): `0` north (row − 1), `1` east (column + 1), `2` south, `3` west;
`d + 1` is a quarter turn clockwise. Rows are numbered `0 … m − 1` from the north, columns
`0 … n − 1` from the west.

### 1.2 The two rows, unfolded

With `QuestionOn` and `Claim` of `Formalization/Framework.lean`, `P = fun _ => True`, and the
model's `admits = True`, `bits = 0`, `time = 0`:

* `obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1 M _` is
  `QuestionOn M (fun _ => True) (Bound.exact 2) (Bound.atMost (fun _ => 2)) Bound.finite
  Bound.finite`, that is

  > there is **no** `alg : GridAlgo` with `alg.robots = 2`, `alg.colours ≤ 2` and
  > `SolvesC alg m n` for **every** admitted grid `(m, n)`.

  The colour bound is for the team of exactly two robots (the statement was corrected on
  24 Oct to this uniform reading). The non-vacuity witness asked for with this shape is
  `QuestionOn.Met M (fun _ => True)`; it exists (`GridStopOneRobot.Chirality…_0_met`), but it is
  moot: the row is false.
* `obligation_optimal_colours_grid_fsync_stop_chirality M _` is the conjunction of
  `Claim M (Bound.exact 2) (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite` (two robots
  with at most three colours solve every admitted grid — proved on 10 Nov,
  `GridTwoChiralityRows.obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0`) **and** the
  `QuestionOn` above.

So both rows hold if and only if no two-robot, two-colour rule (with a start per grid) explores
every admitted grid and stops; and both are refuted by one algorithm with `robots = 2`,
`colours = 2` and `∀ m n, admitted → SolvesC alg m n`. The refutation needs the algorithm on
**every** admitted grid, the thin ones included (two rows, two columns, three rows, three
columns, 3 × 3): a success on large grids only would refute nothing. Section 4 covers them all.

## 2. Literature

| paper | model | result | does it answer the question? |
|---|---|---|---|
| Bramas, Lafourcade, Devismes, *Optimal exclusive perpetual grid exploration by luminous myopic opaque robots with common chirality*, TCS 2023 (ICDCN 2021) — [Bramas2023Chirality], local copy read in full for §2, §3, §6 | finite grids, FSYNC, common chirality, luminous, φ ∈ {1, 2}; **perpetual exclusive** exploration (PFGE); `Init(G)` any non-empty set of starts, the paper's own algorithms use locally defined ones | **Theorem 3**: PFGE is not solvable with two robots, two colours, φ = 1. §6.1: a terminating variant of `V^one_32` with two robots and **seven** colours (the follower counts corners); no lower bound for terminating exploration | **No.** The theorem is about perpetual exploration, and its proof has a gap (below). Its statement is refuted in the generated perpetual model (`GeneratedGridPerpetualRefute.not_lb_colours_chirality`, a 30-view two-colour table, 5 Nov 2026) |
| Nagahama, Ooshita, Inoue, *Terminating grid exploration with myopic luminous robots*, IJNC 12(1), 2022 (arXiv 2102.06006; IPDPS workshops 2021) — [Nagahama2022Grid], local copy | finite grids `a ≥ 2`, `b ≥ 3`; FSYNC/SSYNC/ASYNC; φ ∈ {1, 2}; chirality or not; a node's content is the **multiset** of the colours of the robots on it (§2.2: towers can be written and seen); "an algorithm solves the problem if **there exists** an initial configuration from which every execution solves it" (§2.3) | Table 1, row FSYNC, φ = 1, ℓ = 2 colours, chirality: lower bound **3 robots**, cited to [Bramas2023Chirality]; upper bound 3 (§4.2.7). Row ℓ = 3: two robots (§4.2.5, Algorithm 3). The lower bounds are justified in one sentence: "they are originally given as impossibility results for the perpetual exploration, however they still hold for the terminating exploration. This is because Bramas et al. prove that, if the number of robots is smaller in each assumption, robots cannot visit some nodes" | **This is the source of the survey's row** ("two robots with two colours … Theorem 3, applied to terminating exploration in [Nagahama2022Grid]"). It gives no proof of its own: it rests entirely on Theorem 3 |
| Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021 — [Rauch2021Chirality] | same, **no** chirality, perpetual, exclusive | three robots/three colours (φ = 1), five robots/one colour (φ = 2) | no (other model; no terminating bound) |
| Bramas, Devismes, Durand, Lafourcade, Lamani, *Optimal asynchronous perpetual grid exploration* — [Bramas2026AsyncGrid], local copy | ASYNC, perpetual | cites [Nagahama2022Grid] for the terminating problem only as related work | no |
| Bramas et al., *77 Shades of Grey* (FUN 2026) — [Bramas2026Grey], local copy | other problem | mentions terminating exploration only in the related work | no |
| Ooshita, Tixeuil, *Ring exploration with myopic luminous robots* (Information and Computation; arXiv 1805.03965) | rings | two robots cannot terminate with φ = 1 under FSYNC | no (rings; the grid has walls, which is what the algorithm here uses) |

**What Theorem 3 proves, and where it stops.** The proof (pp. 19–20 of the TCS version) starts
the two robots adjacent in the middle of a large grid, shows that they travel as a pair in a
straight line to a wall, and then claims a trichotomy with a constant `S` independent of the
grid: after reaching the wall the robots (1) stay in a subgrid of size `S` for ever, or (2) stay
in a subgrid of size `S` for a while and then leave the wall and cross back, or (3) stay within
distance `S` of the wall until a corner. In case (2) it concludes that the pair "will end up in
the exact same initial position", so the run is periodic. **The trichotomy is not exhaustive and
case (2) is not argued**: nothing forces the robots to stay in a subgrid of constant size while
they are on the wall. They can separate, walk along the wall to the two corners and come back;
they then meet at the mirror image of the column where they split, so the column where the pair
leaves the wall depends on the width of the grid and changes from one crossing to the next. That
is how the perpetual two-colour table works, and how the table of Section 4 works.

**Does the gap affect this variant?** Yes, completely: the terminating row has no other support
than Theorem 3 (through the one sentence of [Nagahama2022Grid] quoted above). Two further
remarks on the direction of the implication: (i) even a correct Theorem 3 is about *exclusive*
perpetual exploration from the starts of `Init(G)`; the transfer to non-exclusive terminating
exploration needs the proof ("some node is never visited"), not the statement; (ii) the model
of the row is the model of [Nagahama2022Grid] on the points that matter here — towers allowed,
the start chosen by the algorithm for each grid — so the refutation is a refutation of the
entry of their Table 1, not an artefact of the assembler.

**Later papers, errata.** Searches (10 Nov 2026; web search in standard and extended mode, the
titles of the two papers with "erratum", "corrigendum", "two colors", "terminating", years
2024–2026; the local copies of the 2026 papers of the same authors) found **no erratum** to
either paper and **no later paper** that states, corrects or uses the two-robot two-colour
bound for terminating grid exploration.

**Verdict.** The claim "two robots with two colours cannot explore every grid and stop (FSYNC,
φ = 1, chirality)" is **not proved anywhere** and is **false** in the model of
[Nagahama2022Grid] and of the row (Section 4). That a two-colour terminating algorithm for two
robots is new: confidence high (about 90%) — the two papers that discuss the case both assert
it is impossible.

**Not accessed.** The publishers' pages of the two papers (an erratum could exist there without
being indexed); Google Scholar's and Semantic Scholar's "cited by" lists were not walked entry
by entry (the searches above replace them); the IPDPS-workshop version of [Nagahama2022Grid]
(the arXiv abstract of an early version gives two robots with six colours for φ = 1).

## 3. Method

1. Read the model and unfold the rows (Section 1); read the source (Section 2). Since the
   perpetual two-colour table of this repository already ends each crossing in a corner-aware
   way, a terminating algorithm was the likely outcome.
2. The first session wrote by hand a table `v1.py` on 25 views, from the mechanism of the
   perpetual table (the pair crosses the grid, splits on the wall, the robots walk to the two
   corners, come back and meet at the mirror place) with two additions: after meeting, the pair
   **shifts by one node** before leaving the wall, and a pair that leaves next to the east wall
   becomes `(0, 0)` and stops in the corner. It explores and stops on every grid with at least
   three rows and four columns that was tried.
3. `v1` has no working start on the grids with two rows, nor on 3 × 3 (every start was tried:
   `allstarts.py`). The 12 views that `v1` never uses (the towers next to a wall, five views in a
   corner, one on a side) were then chosen by `term_search` (Section 6.1), with the 25 views of
   `v1` fixed; the result is the table `v2.py` of Section 4.1.
4. The runs were then understood phase by phase and proved for all sizes (Section 4); each
   statement of the proof was checked by machine on small sizes (Section 6).
5. The Lean interface was written against the existing proof of the perpetual table
   (`Theorems/GridPerpetualTwoColourTable*.lean`), which uses the same codes, the same
   `stepC`/`runC`, and whose table-independent lemmas are reused (Section 5).

## 4. The result: two robots with two colours explore every admitted grid and stop

### 4.1 The rule (37 views)

Two robots; colours `0` and `1`. Sides are at least 2, so a node has no wall (**open**), one
wall (**side**) or two adjacent walls (**corner**). The rule is written relative to the walls
and to the other robot, so it does not depend on the frame (in Lean: `Rw_rot4`, by `decide`):

* **side**: the frame with the wall *up*; then *right* is clockwise along the boundary (east on
  the north wall, south on the east wall, west on the south wall, north on the west wall),
  *left* is counterclockwise, *down* is away from the wall;
* **corner**: the *cw* neighbour is the next node clockwise along the boundary (north-west
  corner: east; north-east: south; south-east: west; south-west: north), the *ccw* neighbour is
  the other one;
* **open**: `p` is the direction of the other robot, `p+1`, `p+2`, `p+3` are `p` turned
  clockwise by one, two, three quarters.

An action is (new colour, move). "own a, other b" is the robot's colour and the other robot's.

**Open node.**

| view | own 0, other 0 | own 0, other 1 | own 1, other 0 | own 1, other 1 |
|---|---|---|---|---|
| other robot on the neighbour `p` | (0, `p+1`) | (0, `p+1`) | (1, `p+3`) | (1, `p+2`) |

Alone on an open node, or in a tower on an open node: stay, keep the colour. (These are the
only views with a rotational symmetry, so the scheduler never has an effective choice. Alone
with colour `1` occurs; the other two never occur in the runs below.)

**Side node** (one wall).

| view | own 0, other 0 | own 0, other 1 | own 1, other 0 | own 1, other 1 |
|---|---|---|---|---|
| tower | (1, stay) | (1, stay) | (1, right) | (1, right) |
| other robot below | (0, right) | (0, left) | (0, right) | (0, down) |
| other robot on the left | (0, stay) | (0, right) | (1, right) | (1, down) |
| other robot on the right | (1, left) | (1, right) | (1, left) | (0, down) |

Alone on a side: colour `0`: (0, right); colour `1`: (1, left). So a robot alone on a wall
walks along it, clockwise with colour `0`, counterclockwise with colour `1`.

**Corner.**

| view | own 0, other 0 | own 0, other 1 | own 1, other 0 | own 1, other 1 |
|---|---|---|---|---|
| tower | (0, cw) | (0, stay) | (0, ccw) | (1, stay) |
| other robot on the cw neighbour | (0, stay) | (1, cw) | (0, cw) | (0, stay) |
| other robot on the ccw neighbour | (0, cw) | (0, stay) | (0, cw) | (1, cw) |

Alone in a corner: colour `0`: (1, ccw); colour `1`: (0, cw). So a walker that reaches the
corner it was walking to turns back and changes its colour.

In the codes of `v2.py` (and of the Lean `tab`, Section 5): `wt,rel,own,other,colour,move` with
`wt` 0 open / 1 side / 2 corner; `rel` 0 alone, 1 tower, open 2 = neighbour, side 2 below /
3 left / 4 right, corner 2 cw / 3 ccw; move: open 1..4 = `p … p+3`, side 1 right / 2 down /
3 left, corner 1 cw / 2 ccw, 0 stay.

### 4.2 The designated starts

A state is written `⟨node of robot 0, colour; node of robot 1, colour⟩`. For `m` rows and `n`
columns:

| grid | start |
|---|---|
| `m = n = 3` | `T33 = ⟨(0,0), 0; (0,0), 1⟩` (a tower in the corner) |
| `m = 2`, `n ≥ 3` | `SC = ⟨(0,0), 1; (0,1), 1⟩` |
| `n = 2`, `m ≥ 3` | the quarter turn of `SC` of the `2 × m` grid |
| `n = 3`, `m ≥ 4` | the quarter turn of the start of the `3 × m` grid (next two lines) |
| `m ≥ 3`, `n ≥ 4` even | `SA = ⟨(1,0), 0; (1,1), 1⟩` |
| `m ≥ 3`, `n ≥ 5` odd | `SB = ⟨(1,0), 1; (m−2,1), 1⟩` |

The quarter turn is `sig A B : (r, c) ↦ (B − 1 − c, r)`, from the `A × B` grid onto the
`B × A` grid (`GridPerpetualVTwo22.sig`). The rule commutes with it (Section 4.7).

### 4.3 The pair in the open, and the two walls (`m ≥ 3`, `n ≥ 4`)

Named states: `Dn r x = ⟨(r,x), 0; (r,x+1), 1⟩` (the pair going south), `Up r x = ⟨(r,x), 1;
(r,x+1), 0⟩` (the pair going north), `E0 r = ⟨(r,n−2), 0; (r,n−1), 0⟩` (the last pair). Each
line below is one round; the two views and the two entries of the table are given.

**(P1) `Dn r x → Dn (r+1) x`** for `1 ≤ r ≤ m−2`, `1 ≤ x ≤ n−3` (both nodes open).
Robot on `(r,x)`: open, own 0, other 1 at `p` = east: (0, `p+1` = south). Robot on `(r,x+1)`:
open, own 1, other 0 at `p` = west: (1, `p+3` = south).

**(P2) `Up r x → Up (r−1) x`** for `1 ≤ r ≤ m−2`, `1 ≤ x ≤ n−3`.
Robot on `(r,x)`: own 1, other 0 at east: (1, `p+3` = north). Robot on `(r,x+1)`: own 0,
other 1 at west: (0, `p+1` = north).

So `Dn 1 x` reaches `Dn (m−1) x` in `m − 2` rounds and occupies the columns `x, x+1` in the
rows `1 … m−1`; `Up (m−2) x` reaches `Up 0 x` in `m − 2` rounds and occupies the columns
`x, x+1` in the rows `0 … m−2`.

**The north wall.** On the north wall, right = east, left = west, down = south; the north-west
corner has cw = east, ccw = south; the north-east corner has cw = south, ccw = west.

**(N1) split: `Up 0 x → ⟨(0,x−1), 1; (0,x+2), 0⟩`** for `1 ≤ x ≤ n−3`.
Robot on `(0,x)`: side, own 1, other 0 on the right: (1, left). Robot on `(0,x+1)`: side, own 0,
other 1 on the left: (0, right).

**(N2) the walkers.** A robot alone on the row `0` moves by `Ln`:
`(y, 1) ↦ (y−1, 1)` if `y ≥ 1`; `(0, 1) ↦ (1, 0)` (corner: (0, cw)); `(y, 0) ↦ (y+1, 0)` if
`y ≤ n−2`; `(n−1, 0) ↦ (n−2, 1)` (corner: (1, ccw)). For `k ≥ 1` rounds after `Up 0 x` let

* `P(k) = (x−k, 1)` if `k ≤ x`, `(k−x, 0)` if `k > x`;
* `Q(k) = (x+1+k, 0)` if `x+1+k ≤ n−1`, `(2n−3−x−k, 1)` otherwise;

and `wN x k = ⟨(0, P(k)); (0, Q(k))⟩`. Then `wN x 1` is the state after the split, and
**`wN x k → wN x (k+1)` for `1 ≤ k ≤ n−3`**. Proof: `Ln P(k) = P(k+1)` and `Ln Q(k) = Q(k+1)`
by the definitions (at `k = x` the left robot is in the corner with colour `1`; at
`k = n−2−x` the right robot is in the corner with colour `0`; these are the turns), and each
robot is alone, because the columns differ by at least 3: the difference `Q − P` is

* `2k + 1 ≥ 3` while `k ≤ min(x, n−2−x)`;
* `2x + 1 ≥ 3` while `x ≤ k ≤ n−2−x` (uses `x ≥ 1`);
* `2n − 3 − 2x ≥ 3` while `n−2−x ≤ k ≤ x` (uses `x ≤ n−3`);
* `2n − 3 − 2k ≥ 3` while `k ≥ max(x, n−2−x)` and `k ≤ n−3`.

At `k = n−2`: `P = (n−2−x, 0)` (since `n−2 > x`) and `Q = (n−1−x, 1)` (since `x ≥ 1`): the
robots are adjacent again, **at the mirror image of the columns where they split**, with
`y = n−2−x ∈ [1, n−3]`. Between `k = 0` and `k = n−2` the left robot occupies the columns
`0 … x` and the right robot the columns `x+1 … n−1`: the whole row `0`.

**(N3) shift: `⟨(0,y), 0; (0,y+1), 1⟩ → ⟨(0,y+1), 1; (0,y+2), 1⟩`** for `1 ≤ y ≤ n−3`.
Left robot: side, own 0, other 1 on the right: (1, right). Right robot: side, own 1, other 0
on the left: (1, right).

**(N4) leave: `⟨(0,z), 1; (0,z+1), 1⟩ → Dn 1 z`** for `1 ≤ z ≤ n−2`.
Left robot: side, own 1, other 1 on the right: (0, down). Right robot: if `z+1 ≤ n−2`, side,
own 1, other 1 on the left: (1, down); if `z+1 = n−1`, north-east corner, own 1, other 1 on the
ccw neighbour: (1, cw = south).

**Lemma North.** For `1 ≤ x ≤ n−3`: from `Up 0 x` the run reaches `Dn 1 (n−1−x)` after `n`
rounds (1 split, `n−3` walks, 1 shift, 1 leave), and occupies every node of the row `0`.

**Lemma South.** For `1 ≤ x ≤ n−3`: from `Dn (m−1) x` the run reaches `Up (m−2) (n−3−x)` after
`n` rounds and occupies every node of the row `m−1`. Proof: the half turn `ψ` of the grid maps
`Dn (m−1) x` to `Up 0 (n−2−x)` (robots exchanged) and `Dn 1 (x+1)` to `Up (m−2) (n−3−x)`
(robots exchanged), and the rule commutes with `ψ`; apply Lemma North to `n−2−x ∈ [1, n−3]`.
(Read directly on the south wall: right = west, left = east. Split: own 0, other 1 on the left:
(0, right = west); own 1, other 0 on the right: (1, left = east). Walkers: colour `0` west,
colour `1` east, turning in the corners. They meet as `⟨(m−1,y), 1; (m−1,y+1), 0⟩` with
`y = n−2−x`; shift west: own 1, other 0 on the left: (1, right); own 0, other 1 on the right:
(1, right). Leave from `⟨(m−1,z), 1; (m−1,z+1), 1⟩`, `z = n−3−x`: own 1, other 1 on the left:
(1, down = north); own 1, other 1 on the right: (0, down); if `z = 0` the left robot is in the
south-west corner with the other on its ccw neighbour: (1, cw = north).)

**The last descent and the terminal state.**

**(F1) `Dn 1 (n−2) → E0 2`.** Robot on `(1,n−2)`: open (`n−2 ≥ 1`, row `1 ≤ m−2`), own 0, other
1 at east: (0, south). Robot on `(1,n−1)`: side (east wall: right = south, down = west), own 1,
other 0 below: (0, right = south).

**(F2) `E0 r → E0 (r+1)`** for `2 ≤ r ≤ m−2`. Robot on `(r,n−2)`: open, own 0, other 0 at east:
(0, `p+1` = south). Robot on `(r,n−1)`: side, own 0, other 0 below: (0, right = south).

**(F3) `E0 (m−1)` is terminal.** Robot on `(m−1,n−2)`: side (south wall), own 0, other 0 on the
left: (0, stay). Robot on `(m−1,n−1)`: south-east corner (cw = west), own 0, other 0 on the cw
neighbour: (0, stay).

So from `Dn 1 (n−2)` the run stops in `E0 (m−1)` after `m − 2` rounds and occupies the columns
`n−2, n−1` in the rows `1 … m−1`.

### 4.4 The main statement

**Lemma Main.** Let `m ≥ 3`, `n ≥ 4`, `x` odd, `1 ≤ x ≤ n−3`. From `Up (m−2) x` the run stops
in `E0 (m−1)`, and it occupies: the whole row `0`; the columns `1 … x+1` in the rows
`0 … m−2`; the columns `n−2`, `n−1` in every row.

Proof, by induction on `x`.
* `x = 1`: (P2) to `Up 0 1` (columns 1, 2, rows `0 … m−2`); Lemma North to `Dn 1 (n−2)` (row
  `0`); (F1)–(F3).
* `x ≥ 3`: (P2) to `Up 0 x` (columns `x, x+1`, rows `0 … m−2`); Lemma North to
  `Dn 1 (n−1−x)` (row `0`), where `1 ≤ n−1−x ≤ n−4`; (P1) to `Dn (m−1) (n−1−x)`; Lemma South
  (allowed: `1 ≤ n−1−x ≤ n−3`) to `Up (m−2) (n−3−(n−1−x)) = Up (m−2) (x−2)`; the induction
  hypothesis for `x − 2` (odd, `≥ 1`) gives the stop, the row `0`, the columns `1 … x−1` and
  the last two columns.

One cycle `Up (m−2) x → Up (m−2) (x−2)` lasts `2n + 2(m−2)` rounds, so the run lasts
`O(n (m + n))` rounds.

### 4.5 The two preludes (`m ≥ 3`, `n ≥ 4`)

**Class A (the start `SA`; used for `n` even).** `WA r = ⟨(r,0), 0; (r,1), 1⟩`, `SA = WA 1`.
On the west wall: right = north, left = south, down = east.

* (A1) `WA r → WA (r+1)` for `1 ≤ r ≤ m−2`: robot on `(r,0)`: side, own 0, other 1 below:
  (0, left = south); robot on `(r,1)`: open, own 1, other 0 at west: (1, `p+3` = south).
* (A2) `WA (m−1) → ⟨(m−1,0), 0; (m−1,2), 1⟩`: south-west corner (cw = north, ccw = east), own 0,
  other 1 on the ccw neighbour: (0, stay); robot on `(m−1,1)`: side (south wall), own 1, other 0
  on the right: (1, left = east).
* (A3) `⟨(m−1,0), 0; (m−1,2), 1⟩ → ⟨(m−1,1), 1; (m−1,3), 1⟩`: corner, alone, colour 0:
  (1, ccw = east); side (`2 ≤ n−2`), alone, colour 1: (1, left = east).
* (A4) `⟨(m−1,j), 1; (m−1,j+2), 1⟩ → ⟨(m−1,j+1), 1; (m−1,j+3), 1⟩` for `1 ≤ j ≤ n−4`: both on
  the side, alone (two columns apart), colour 1: east.
* (A5) `⟨(m−1,n−3), 1; (m−1,n−1), 1⟩ → ⟨(m−1,n−2), 1; (m−1,n−2), 0⟩`: side, alone, colour 1:
  east; south-east corner, alone, colour 1: (0, cw = west). A **tower**.
* (A6) `⟨(m−1,n−2), 1; (m−1,n−2), 0⟩ → ⟨(m−1,n−3), 1; (m−1,n−2), 1⟩`: tower on a side, own 1,
  other 0: (1, right = west); own 0, other 1: (1, stay).
* then the leave of Lemma South with `z = n−3 ≥ 1`: `→ Up (m−2) (n−3)`.

So from `SA` the run reaches `Up (m−2) (n−3)` after `(m−2) + 2 + (n−4) + 2 + 1` rounds, and
occupies the column `0` in the rows `1 … m−1` and the whole row `m−1` (the first robot the
columns `0 … n−2`, the second the columns `1 … n−1`).

**Class B (the start `SB`; used for `n ≥ 5` odd).** `HB r = ⟨(r,0), 1; (m−2,1), 1⟩`,
`SB = HB 1`.

* (B1) `HB r → HB (r+1)` for `1 ≤ r ≤ m−3`: robot on `(r,0)`: side, alone (the other robot is
  on `(m−2,1)`, not a neighbour since `r ≠ m−2`), colour 1: (1, left = south); robot on
  `(m−2,1)`: open, alone, colour 1: stay.
* (B2) `HB (m−2) → Dn (m−2) 1`: robot on `(m−2,0)`: side, own 1, other 1 below: (0, down =
  east); robot on `(m−2,1)`: open, own 1, other 1 at west: (1, `p+2` = east).
* (P1): `Dn (m−2) 1 → Dn (m−1) 1`; Lemma South with `x = 1`: `→ Up (m−2) (n−4)`.

So from `SB` the run reaches `Up (m−2) (n−4)` (`n−4 ≥ 1`) and occupies the column `0` in the
rows `1 … m−2` and the whole row `m−1`.

**Theorem W (wide grids).** For `m ≥ 3` and `n ≥ 4`, from `SA` if `n` is even and from `SB` if
`n` is odd, the run stops and every node is occupied.

Proof. `n` even: the prelude A, then Lemma Main with `x = n−3` (odd, `1 ≤ x ≤ n−3`). Occupied:
the row `m−1` and the column `0` below the row `0` (prelude); the row `0`, the columns
`1 … n−2` in the rows `0 … m−2`, and the column `n−1` (Main). That is every node.
`n` odd: the prelude B, then Lemma Main with `x = n−4` (odd, `≥ 1` since `n ≥ 5`). Occupied:
the row `m−1` and the column `0` in the rows `1 … m−2` (prelude); the row `0`, the columns
`1 … n−3` in the rows `0 … m−2`, and the columns `n−2`, `n−1` (Main). Every node again. ∎

(Why two classes: the columns of the pair going north go down by two at each cycle, and the run
ends by the east wall exactly when they reach `1`; so the first of them must be odd. With `n`
even the first is `n−3`, with `n` odd it is `n−4`.)

### 4.6 Two rows (`m = 2`, `n ≥ 3`), and the 3 × 3 grid

On the grid with two rows every node is on a wall. Row `0`: right = east, down = south. Row
`1`: right = west, left = east, down = north. Corners: north-west cw = east, ccw = south;
north-east cw = south, ccw = west; south-east cw = west, ccw = north; south-west cw = north,
ccw = east. Let `osc t` be "on `(0,0)` with colour `0`" if `t` is odd and "on `(1,0)` with
colour `1`" if `t` is even: a robot alone in the corner `(0,0)` with colour `0` goes to `(1,0)`
with colour `1` ((1, ccw)), and alone in `(1,0)` with colour `1` it goes back to `(0,0)` with
colour `0` ((0, cw)).

* (C0) `SC = ⟨(0,0), 1; (0,1), 1⟩ → ⟨(0,0), 0; (1,1), 1⟩`: corner, own 1, other 1 on the cw
  neighbour: (0, stay); side, own 1, other 1 on the left: (1, down).
* (C1) `K1 t = ⟨osc t; (1,t), 1⟩ → K1 (t+1)` for `1 ≤ t ≤ n−2`: the first robot is alone in its
  corner (the other is on `(1,t)` with `t ≥ 1`, and `t ≥ 2` when the first is on `(1,0)`), the
  second is alone on the side with colour 1: east.
* (C2) `K1 (n−1) → K2 n`, and `K2 t = ⟨osc t; (1, 2n−2−t), 0⟩ → K2 (t+1)` for
  `n ≤ t ≤ 2n−3`: the second robot, alone in the south-east corner with colour 1: (0, cw =
  west); then alone on the side with colour 0: west. It is on the column `1` only at
  `t = 2n−3`, which is odd, when the first robot is on `(0,0)`: not a neighbour.
* `K2 (2n−2) = ⟨(1,0), 1; (1,0), 0⟩`: a tower in the south-west corner.
* (C3) `⟨(1,0), 1; (1,0), 0⟩ → ⟨(1,1), 0; (1,0), 0⟩`: tower in a corner, own 1, other 0:
  (0, ccw = east); own 0, other 1: (0, stay).
* (C4) `⟨(1,1), 0; (1,0), 0⟩ → ⟨(1,2), 1; (0,0), 0⟩`: side, own 0, other 0 on the right:
  (1, left = east); corner, own 0, other 0 on the ccw neighbour: (0, cw = north).
* (C5) the same trip with the roles exchanged: `J1 j = ⟨(1,2+j), 1; osc (j+1)⟩ → J1 (j+1)` for
  `0 ≤ j ≤ n−4`; `J1 (n−3) → J2 1`; `J2 i = ⟨(1,n−1−i), 0; osc (n−2+i)⟩ → J2 (i+1)` for
  `1 ≤ i ≤ n−3` (the walker is on a column `≥ 2`, so both robots are alone).
* `J2 (n−2) = ⟨(1,1), 0; (1,0), 1⟩` (`2n−4` is even, whatever the parity of `n`).
* (C6) `⟨(1,1), 0; (1,0), 1⟩ → ⟨(1,0), 1; (0,0), 0⟩`: side, own 0, other 1 on the right:
  (1, right = west); corner, own 1, other 0 on the ccw neighbour: (0, cw = north).
* (C7) `⟨(1,0), 1; (0,0), 0⟩ → ⟨(0,0), 0; (0,0), 0⟩`: south-west corner, own 1, other 0 on the cw
  neighbour: (0, cw = north); north-west corner, own 0, other 1 on the ccw neighbour: (0, stay).
* (C8) tower `(0,0)`, colours `0, 0` → tower `(0,1)`, colours `0, 0`: tower in a corner, own 0,
  other 0: (0, cw = east), for both robots (they have the same view, and a corner has one frame).
* (C9) tower `(0,1)`, colours `0, 0` → tower `(0,1)`, colours `1, 1`: tower on a side, own 0,
  other 0: (1, stay).
* (C10) tower `(0,c)`, colours `1, 1` → tower `(0,c+1)`, colours `1, 1`, for `1 ≤ c ≤ n−2`:
  tower on a side, own 1, other 1: (1, right = east).
* (C11) the tower on `(0,n−1)` with colours `1, 1` is terminal: tower in a corner, own 1,
  other 1: (1, stay).

**Theorem T (two rows).** For `n ≥ 3`, from `SC` the run stops after `5n − 3` rounds, and every
node is occupied: `(0,0)` at the start, `(1,0)` at round 2, `(1,c)` for `1 ≤ c ≤ n−1` by the
first trip, `(0,c)` for `1 ≤ c ≤ n−1` by the tower. ∎

**The 3 × 3 grid**, from `T33`, round by round (7 rounds; every node is occupied):

| round | state | views and actions |
|---|---|---|
| 0 | `⟨(0,0),0; (0,0),1⟩` | corner tower, own 0 other 1: (0, stay); own 1 other 0: (0, ccw = south) |
| 1 | `⟨(0,0),0; (1,0),0⟩` | corner, 0, other 0 on ccw: (0, cw = east); west side, 0, other 0 on the right: (1, left = south) |
| 2 | `⟨(0,1),0; (2,0),1⟩` | side alone 0: east; corner alone 1: (0, cw = north) |
| 3 | `⟨(0,2),0; (1,0),0⟩` | corner alone 0: (1, ccw = west); side alone 0: (0, right = north) |
| 4 | `⟨(0,1),1; (0,0),0⟩` | side, 1, other 0 on the left: (1, right = east); corner, 0, other 1 on cw: (1, cw = east) |
| 5 | `⟨(0,2),1; (0,1),1⟩` | corner, 1, other 1 on ccw: (1, cw = south); side, 1, other 1 on the right: (0, down) |
| 6 | `⟨(1,2),1; (1,1),0⟩` | east side, 1, other 0 below: (0, right = south); open, 0, other 1 at east: (0, south) |
| 7 | `⟨(2,2),0; (2,1),0⟩` | terminal, as (F3) |

### 4.7 Every admitted grid

**Frame independence.** In every view the action is defined from the walls and the other robot,
so turning the neighbourhood turns the move with it; at the two symmetric views (alone or tower
on an open node) the robot stays. Hence, under every admissible scheduler, the run of the model
is the run described above (`world_move`, `runC_iter` in Section 5; proved).

**The quarter turn.** For the same reason the rule commutes with the quarter turn `sig A B`:
the run of the `B × A` grid from `sig`(state) is `sig` of the run of the `A × B` grid, round by
round; a terminal state is carried to a terminal state, and the occupied nodes to their images.

**Theorem (two robots, two colours).** For every admitted grid — `(2 ≤ m ∧ 3 ≤ n) ∨
(3 ≤ m ∧ n = 2)` — the rule of Section 4.1 with the start of Section 4.2 explores the grid and
stops, for every admissible scheduler.

Proof. `m = n = 3`: the table of Section 4.6. `m = 2` (`n ≥ 3`): Theorem T. `n = 2` (`m ≥ 3`):
the quarter turn of Theorem T for the `2 × m` grid. `n = 3` and `m ≥ 4`: the quarter turn of
Theorem W for the `3 × m` grid (3 rows, `m ≥ 4` columns). Otherwise `m ≥ 3` and `n ≥ 4`:
Theorem W. ∎

**Consequences for the rows.** The algorithm has `robots = 2`, `colours = 2` and solves every
admitted grid, so it is a witness of
`Claim M (Bound.exact 2) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite`, which is the
negation of the body of
`obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1`, and of the second conjunct of
`obligation_optimal_colours_grid_fsync_stop_chirality`. Both rows become **NEGATION PROVED**
once Section 5 is ported; until then they should read "STATED ONLY — refuted on paper,
`proof/grid-two-colour-chirality-lower.md`".

**For the survey.** In the variant `grid-fsync-stop-chirality`: the lower bound "colours ≥ 3
(two robots)" and the optimality note "three for two robots" are false in the model of
[Nagahama2022Grid]; two robots with two colours suffice. Consequently the note of the result
"3 robots, 2 colours — optimal in robots for two colours" is false as well (the entry "lower
bound 3" of Table 1 of [Nagahama2022Grid] for φ = 1, ℓ = 2, chirality).

## 5. Lean interface for the port

The whole interface is in `search/grid-two-colour-lower/interface.lean` (460 lines) and
compiles from the root with `lake env lean search/grid-two-colour-lower/interface.lean`: no
error; the only warnings are "declaration uses sorry" for the statements listed below as *to
prove*. It is a design file: nothing was added to the library.

**Reuse.** The proof of the perpetual two-colour table
(`Theorems/GridPerpetualTwoColourTable{,Walk,Main,Thin,Two,Solves}.lean`, 3 086 lines) is the
template: same view codes, same `stepC`, `runC`, `AdmissibleC`, `moveG` (those of
`Assemble/LuminousGridVariants.lean`, which the terminating model uses). Table-independent
declarations are **reused as they are** (opened from
`MobilityMatters.Theorems.GridPerpetualTwoColourTable`): `Cl cl isR wl ol dn ocOf sideRel
cornerOf mvMap g4 g4_eta mvMap_rot_comp mvMap_rot0 St toC fc contentG_toC fn nbhdG_toC rots_rot
moveG_mvMap sigS swap psiS OnG onG_sig sig_inj fc_sig nbr_lt fn_sig fc_swap moveG_lt onG_swap
Occ occ_swap psi psi_eq psiS_eq psiS_psiS onG_psi`, and `sig nbr_sig sig_lt` of
`GridPerpetualVTwo22`. Everything that mentions the rule is restated in the new namespace
`MobilityMatters.Theorems.GridStopTwoColourTable` (the proofs are the template's, word for
word, unless said otherwise).

### 5.1 File `Theorems/GridStopTwoColourTable.lean` (about 600 lines)

Proved in `interface.lean` (copy):

```lean
def tab : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)          -- the 37 entries of Section 4.1
def act (wt rel : ℕ) (own : Fin 2) (oc : ℕ) (an : Dir) : Fin 2 × Move
def twc (own : Fin 2) : GCell → Option (Fin 2)     -- the colour of the robot on the same node
def Rw (col : Fin 2) (tow : Option (Fin 2)) (g : Dir → Cl) : Fin 2 × Move
lemma Rw_rot4 : ∀ (col : Fin 2) (tow : Option (Fin 2)) (a b c d : Cl) (k : Dir),
    mvMap (rot k) (Rw col tow (fun j => g4 a b c d (rot k j))) = Rw col tow (g4 a b c d)
                                                    -- decide +kernel, 15 000 cases, seconds
lemma Rw_rot (col : Fin 2) (tow : Option (Fin 2)) (g : Dir → Cl) (k : Dir) :
    mvMap (rot k) (Rw col tow (fun j => g (rot k j))) = Rw col tow g
def mvR (m n : ℕ) (s : St) (x : ℕ × ℕ) (c : Fin 2) : GBot 2 :=
  moveG m n x (Rw c (twc c (fc s x)) (fun d => cl (fn m n s x d))) id
def nextS (m n : ℕ) (s : St) : St
lemma world_move (m n : ℕ) (pos : ℕ × ℕ) (col : Fin 2) (tow : Option (Fin 2)) (N : Dir → GCell)
    (ρ : Dir → Dir) (hρ : ρ ∈ rots) (hreal : ∀ j, N (ρ j) = canonR N j) :
    moveG m n pos (Rw col tow (fun j => cl (canonR N j))) ρ =
      moveG m n pos (Rw col tow (fun d => cl (N d))) id
def wstep (m n : ℕ) (c : GConfig 2 2) : GConfig 2 2
lemma wstep_toC (m n : ℕ) (s : St) : wstep m n (toC s) = toC (nextS m n s)
def Halts (m n : ℕ) (s : St) (V : ℕ × ℕ → Prop) : Prop :=
  ∃ k, nextS m n ((nextS m n)^[k] s) = (nextS m n)^[k] s ∧
    ∀ v, V v → ∃ i ≤ k, Occ ((nextS m n)^[i] s) v
lemma iter_fixed {m n : ℕ} {u : St} (h : nextS m n u = u) : ∀ j, (nextS m n)^[j] u = u
```

The only new idea against the template is the tower: the template's `Rw` takes `tow : Bool` and
stays in a tower; here `tow : Option (Fin 2)` is the colour of the co-located robot, read by
`twc` from the content of the own node (`[2,0]`, `[0,2]`, `[1,1]`), and `Rw` applies the rows
`rel = 1` of the table on a side and in a corner.

To prove (template's proofs with `tw` replaced by `twc c`; `fc_sig` gives the tower part):

```lean
theorem nextS_sigma {A B : ℕ} {s : St} (h : OnG A B s) :
    nextS B A (sigS A B s) = sigS A B (nextS A B s)
theorem nextS_swap (m n : ℕ) (s : St) : nextS m n (swap s) = swap (nextS m n s)
-- and, as in the template: Rw_rot1, mvR_sig, iter_swap, onG_next, onG_iter, iter_sigma
def Tour (m n : ℕ) (s t : St) (V : ℕ × ℕ → Prop) : Prop :=
  ∃ k, ((nextS m n)^[k] s = t ∨ (nextS m n)^[k] s = swap t) ∧
    ∀ v, V v → ∃ i ≤ k, Occ ((nextS m n)^[i] s) v
-- and, as in the template: tour_swap_start, tour_swap_end, tour_mono, tour_trans, tour_refl,
-- tour_of_eq, tour_walk, tour_step, tour_sigma, tour_psi
theorem halts_of_tour {m n : ℕ} {s t : St} {V W : ℕ × ℕ → Prop} (h1 : Tour m n s t V)
    (h2 : Halts m n t W) : Halts m n s (fun v => V v ∨ W v)
theorem halts_mono {m n : ℕ} {s : St} {V W : ℕ × ℕ → Prop} (h : Halts m n s V)
    (hW : ∀ v, W v → V v) : Halts m n s W
theorem halts_sigma {A B : ℕ} {s : St} {V : ℕ × ℕ → Prop} (hs : OnG A B s)
    (h : Halts A B s V) : Halts B A (sigS A B s) (fun v => ∃ u, V u ∧ sig A B u = v)
```

`halts_of_tour`: if the tour ends in `swap t`, use `iter_swap` and `nextS_swap` (a fixed point
exchanged is a fixed point) and `occ_swap`. `halts_sigma`: `iter_sigma` and `nextS_sigma`, as
`tour_sigma`.

### 5.2 File `Theorems/GridStopTwoColourTableWalk.lean` (about 700 lines)

One-round helpers, as in the template's Walk file (`robC`, `e4`, `gW`, `ex_e4'`, `cl_fc`,
`nbr_ne`, `mvR_adj`, `mvR_far`, `far_of`, `moveG_step`, `moveG_stay`, `nextS_mk`, the macros
`exs`, `padj`, `qadj`, `pfars`, `qfars`, `trule`), with `Rw c none …` in place of
`Rw c false …`, plus one helper for a tower:

```lean
lemma mvR_tow {m n : ℕ} {s : St} {x : ℕ × ℕ} {c cb c' : Fin 2} {e : Dir → Bool} {mv : Move}
    (hs : (s.p = x ∧ s.a = c ∧ s.q = x ∧ s.b = cb) ∨ (s.q = x ∧ s.b = c ∧ s.p = x ∧ s.a = cb))
    (he : ex m n x = e) (hR : Rw c (some cb) (gW e none 0) = (c', mv)) :
    mvR m n s x c = moveG m n x (c', mv) id
```

Then (all in `interface.lean` with these signatures; `variable {m n : ℕ}`):

```lean
def Dn (r x : ℕ) : St := ⟨(r, x), 0, (r, x + 1), 1⟩
def Up (r x : ℕ) : St := ⟨(r, x), 1, (r, x + 1), 0⟩
def E0 (n r : ℕ) : St := ⟨(r, n - 2), 0, (r, n - 1), 0⟩
lemma st_down {r x : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    nextS m n (Dn r x) = Dn (r + 1) x                                          -- (P1)
lemma st_up {r x : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    nextS m n (Up r x) = Up (r - 1) x                                          -- (P2)
lemma st_splitN {x : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) :
    nextS m n (Up 0 x) = ⟨(0, x - 1), 1, (0, x + 2), 0⟩                        -- (N1)
def Ln (n : ℕ) (x : ℕ × Fin 2) : ℕ × Fin 2 :=
  if x.2 = 1 then (if x.1 = 0 then (1, 0) else (x.1 - 1, 1))
  else (if x.1 + 1 = n then (x.1 - 1, 1) else (x.1 + 1, 0))
lemma lone_N {y : ℕ} {s : St} {c : Fin 2} {z : ℕ × ℕ} {cz : Fin 2} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hy : y < n)
    (hs : (s.p = (0, y) ∧ s.q = z ∧ s.b = cz) ∨ (s.q = (0, y) ∧ s.p = z ∧ s.a = cz))
    (hz : (0, y) ≠ z) (hfar : ∀ d, nbrPos m n (0, y) d ≠ some z)
    (hcorner : (c = 1 → y + 1 < n) ∧ (c = 0 → 1 ≤ y)) :
    mvR m n s (0, y) c = ⟨(0, (Ln n (y, c)).1), (Ln n (y, c)).2⟩
def pN (x k : ℕ) : ℕ × Fin 2 := if k ≤ x then (x - k, 1) else (k - x, 0)
def qN (n x k : ℕ) : ℕ × Fin 2 := if x + 1 + k < n then (x + 1 + k, 0) else (2 * n - 3 - x - k, 1)
def wN (n x k : ℕ) : St := ⟨(0, (pN x k).1), (pN x k).2, (0, (qN n x k).1), (qN n x k).2⟩
lemma st_walkN {x k : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) (hk1 : 1 ≤ k)
    (hk : k + 3 ≤ n) : nextS m n (wN n x k) = wN n x (k + 1)                    -- (N2)
lemma st_shiftN {y : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ y) (h4 : y + 3 ≤ n) :
    nextS m n ⟨(0, y), 0, (0, y + 1), 1⟩ = ⟨(0, y + 1), 1, (0, y + 2), 1⟩      -- (N3)
lemma st_leaveN {z : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ z) (h4 : z + 2 ≤ n) :
    nextS m n ⟨(0, z), 1, (0, z + 1), 1⟩ = Dn 1 z                              -- (N4)
theorem tour_north {x : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) :
    Tour m n (Up 0 x) (Dn 1 (n - 1 - x)) (fun v => v.1 = 0 ∧ v.2 < n)
theorem tour_south {x : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) :
    Tour m n (Dn (m - 1) x) (Up (m - 2) (n - 3 - x)) (fun v => v.1 = m - 1 ∧ v.2 < n)
theorem tour_down {x : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    Tour m n (Dn 1 x) (Dn (m - 1) x) (fun v => 1 ≤ v.1 ∧ v.1 < m ∧ (v.2 = x ∨ v.2 = x + 1))
theorem tour_up {x : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    Tour m n (Up (m - 2) x) (Up 0 x) (fun v => v.1 + 1 < m ∧ (v.2 = x ∨ v.2 = x + 1))
lemma st_last1 (hm : 3 ≤ m) (hn : 4 ≤ n) : nextS m n (Dn 1 (n - 2)) = E0 n 2   -- (F1)
lemma st_last2 {r : ℕ} (h1 : 2 ≤ r) (h2 : r + 1 < m) (hn : 4 ≤ n) :
    nextS m n (E0 n r) = E0 n (r + 1)                                          -- (F2)
lemma st_final (hm : 3 ≤ m) (hn : 4 ≤ n) : nextS m n (E0 n (m - 1)) = E0 n (m - 1)  -- (F3)
theorem halts_last (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Halts m n (Dn 1 (n - 2)) (fun v => 1 ≤ v.1 ∧ v.1 < m ∧ (v.2 + 2 = n ∨ v.2 + 1 = n))
```

Notes for the port. `st_walkN`: split on `k ≤ x`, `k = x`, … exactly as the four cases of the
distance in (N2); each robot by `lone_N`, the hypothesis `hfar` from `far_of` and `omega`
(template: `pw`, `qw`, `pw_next`, `qw_next`, `pw_qw_far`, `tour_walkers`, lines 333–404 of the
Walk file — the same walk on the south row). `wN n x 1` is the right-hand side of `st_splitN`
and `wN n x (n - 2) = ⟨(0, n - 2 - x), 0, (0, n - 1 - x), 1⟩` (both by `simp [wN, pN, qN]` and
`omega`). `tour_north`: `tour_step`, `tour_walk` on `wN n x`, two `tour_step`; the coverage of
the row `0`: a column `y ≤ x` is `pN x (x - y)`, a column `y ≥ x + 1` is `qN n x (y - x - 1)`
(`k = 0` being `Up 0 x` itself). `tour_south`: `tour_psi` applied to
`tour_north (x := n - 2 - x)`, then `psiS_eq` to rewrite the two ends
(`psiS m n (Up 0 (n-2-x)) = swap (Dn (m-1) x)`, `psiS m n (Dn 1 (x+1)) = swap (Up (m-2) (n-3-x))`),
`tour_swap_start`, `tour_swap_end`, `tour_mono` (template: `tour_psi'`, `tour_N`).
`tour_down`, `tour_up`: iterate `st_down`, `st_up` (template: `iter_run`). `halts_last`:
`st_last1`, iterate `st_last2`, `st_final`; if `m = 3` then `E0 n 2 = E0 n (m - 1)`.

### 5.3 File `Theorems/GridStopTwoColourTableMain.lean` (about 450 lines)

```lean
def MainV (m n x : ℕ) (v : ℕ × ℕ) : Prop :=
  v.1 < m ∧ v.2 < n ∧ (v.1 = 0 ∨ (v.1 + 1 < m ∧ 1 ≤ v.2 ∧ v.2 ≤ x + 1) ∨ v.2 + 2 = n ∨ v.2 + 1 = n)
theorem halts_main (hm : 3 ≤ m) : ∀ j x, x = 2 * j + 1 → x + 3 ≤ n →
    Halts m n (Up (m - 2) x) (MainV m n x)                                   -- Lemma Main
def WA (r : ℕ) : St := ⟨(r, 0), 0, (r, 1), 1⟩
def HB (m r : ℕ) : St := ⟨(r, 0), 1, (m - 2, 1), 1⟩
lemma st_a1 {r : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (hn : 4 ≤ n) : nextS m n (WA r) = WA (r + 1)
lemma st_a2 (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n (WA (m - 1)) = ⟨(m - 1, 0), 0, (m - 1, 2), 1⟩
lemma st_a3 (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(m - 1, 0), 0, (m - 1, 2), 1⟩ = ⟨(m - 1, 1), 1, (m - 1, 3), 1⟩
lemma st_a4 {j : ℕ} (hm : 3 ≤ m) (h1 : 1 ≤ j) (h2 : j + 4 ≤ n) :
    nextS m n ⟨(m - 1, j), 1, (m - 1, j + 2), 1⟩ = ⟨(m - 1, j + 1), 1, (m - 1, j + 3), 1⟩
lemma st_a5 (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(m - 1, n - 3), 1, (m - 1, n - 1), 1⟩ = ⟨(m - 1, n - 2), 1, (m - 1, n - 2), 0⟩
lemma st_a6 (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(m - 1, n - 2), 1, (m - 1, n - 2), 0⟩ = ⟨(m - 1, n - 3), 1, (m - 1, n - 2), 1⟩
lemma st_leaveS {z : ℕ} (hm : 3 ≤ m) (h1 : 1 ≤ z) (h2 : z + 3 ≤ n) :
    nextS m n ⟨(m - 1, z), 1, (m - 1, z + 1), 1⟩ = Up (m - 2) z
lemma st_b1 {r : ℕ} (h1 : 1 ≤ r) (h2 : r + 2 < m) (hn : 4 ≤ n) :
    nextS m n (HB m r) = HB m (r + 1)
lemma st_b2 (hm : 3 ≤ m) (hn : 4 ≤ n) : nextS m n (HB m (m - 2)) = Dn (m - 2) 1
theorem tour_preA (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Tour m n SA (Up (m - 2) (n - 3))
      (fun v => v.1 < m ∧ v.2 < n ∧ (v.1 = m - 1 ∨ (1 ≤ v.1 ∧ v.2 = 0)))
theorem tour_preB (hm : 3 ≤ m) (hn : 5 ≤ n) :
    Tour m n (SB m) (Up (m - 2) (n - 4))
      (fun v => v.1 < m ∧ v.2 < n ∧ (v.1 = m - 1 ∨ (1 ≤ v.1 ∧ v.2 = 0)))
theorem halts_wide (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Halts m n (wide m n) (fun v => v.1 < m ∧ v.2 < n)                        -- Theorem W
```

`halts_main`: induction on `j`, as in Section 4.4 (`j = 0`: `tour_up`, `tour_north`,
`halts_last`; `j + 1`: `tour_up`, `tour_north`, `tour_down`, `tour_south`, the hypothesis for
`j`, where `n - 3 - (n - 1 - x) = x - 2` by `omega`), then `halts_mono` with `omega` on `MainV`.
`st_a5`, `st_a6` use `mvR_tow` (`st_a6`) and two `mvR_far` (`st_a5`). `tour_preB` uses
`tour_south (x := 1)`; note that the stated coverage of `tour_preB` holds because the row
`m − 1` contains `(m−1, 0)` (so "column 0, rows ≥ 1" needs the walker only for the rows
`1 … m−2`). `halts_wide`: `unfold wide`, split on `n % 2 = 0`; `n - 3 = 2 * ((n - 4) / 2) + 1`,
resp. `n - 4 = 2 * ((n - 5) / 2) + 1`.

### 5.4 File `Theorems/GridStopTwoColourTableTwo.lean` (about 350 lines)

```lean
def osc (t : ℕ) : (ℕ × ℕ) × Fin 2 := if t % 2 = 1 then ((0, 0), 0) else ((1, 0), 1)
def K1 (t : ℕ) : St := ⟨(osc t).1, (osc t).2, (1, t), 1⟩
def K2 (n t : ℕ) : St := ⟨(osc t).1, (osc t).2, (1, 2 * n - 2 - t), 0⟩
def J1 (j : ℕ) : St := ⟨(1, 2 + j), 1, (osc (j + 1)).1, (osc (j + 1)).2⟩
def J2 (n i : ℕ) : St := ⟨(1, n - 1 - i), 0, (osc (n - 2 + i)).1, (osc (n - 2 + i)).2⟩
def Tw (c : ℕ) (a : Fin 2) : St := ⟨(0, c), a, (0, c), a⟩
lemma st_c0 (hn : 3 ≤ n) : nextS 2 n SC = K1 1
lemma st_c1 {t : ℕ} (h1 : 1 ≤ t) (h2 : t + 2 ≤ n) : nextS 2 n (K1 t) = K1 (t + 1)
lemma st_c2 (hn : 3 ≤ n) : nextS 2 n (K1 (n - 1)) = K2 n n
lemma st_c2' {t : ℕ} (h1 : n ≤ t) (h2 : t + 3 ≤ 2 * n) : nextS 2 n (K2 n t) = K2 n (t + 1)
lemma st_c3 (hn : 3 ≤ n) : nextS 2 n ⟨(1, 0), 1, (1, 0), 0⟩ = ⟨(1, 1), 0, (1, 0), 0⟩
lemma st_c4 (hn : 3 ≤ n) : nextS 2 n ⟨(1, 1), 0, (1, 0), 0⟩ = J1 0
lemma st_c5 {j : ℕ} (h : j + 4 ≤ n) : nextS 2 n (J1 j) = J1 (j + 1)
lemma st_c5t (hn : 3 ≤ n) : nextS 2 n (J1 (n - 3)) = J2 n 1
lemma st_c5' {i : ℕ} (h1 : 1 ≤ i) (h2 : i + 3 ≤ n) : nextS 2 n (J2 n i) = J2 n (i + 1)
lemma st_c6 (hn : 3 ≤ n) : nextS 2 n ⟨(1, 1), 0, (1, 0), 1⟩ = ⟨(1, 0), 1, (0, 0), 0⟩
lemma st_c7 (hn : 3 ≤ n) : nextS 2 n ⟨(1, 0), 1, (0, 0), 0⟩ = Tw 0 0
lemma st_c8 (hn : 3 ≤ n) : nextS 2 n (Tw 0 0) = Tw 1 0
lemma st_c9 (hn : 3 ≤ n) : nextS 2 n (Tw 1 0) = Tw 1 1
lemma st_c10 {c : ℕ} (h1 : 1 ≤ c) (h2 : c + 2 ≤ n) : nextS 2 n (Tw c 1) = Tw (c + 1) 1
lemma st_c11 (hn : 3 ≤ n) : nextS 2 n (Tw (n - 1) 1) = Tw (n - 1) 1
theorem halts_two {n : ℕ} (hn : 3 ≤ n) : Halts 2 n SC (fun v => v.1 < 2 ∧ v.2 < n)   -- Theorem T
theorem halts_33 : Halts 3 3 T33 (fun v => v.1 < 3 ∧ v.2 < 3)
```

In the steps with `osc`, split on the parity of the index first (`Nat.mod_two_eq_zero_or_one`),
so that both sides are explicit states. Connections: `K2 n (2 * n - 2) = ⟨(1,0), 1, (1,0), 0⟩`
and `J2 n (n - 2) = ⟨(1,1), 0, (1,0), 1⟩` (`simp [K2, J2, osc]`, `omega`). `halts_two`: a chain
of `tour_step`/`tour_walk`, then the fixed point `st_c11`; coverage as in Theorem T.
`halts_33`: `⟨7, by decide +kernel, …⟩` (or the table of Section 4.6 by eight `nextS_mk`).

### 5.5 File `Theorems/GridStopTwoColourTableSolves.lean` (about 150 lines)

```lean
def SA : St := ⟨(1, 0), 0, (1, 1), 1⟩
def SB (m : ℕ) : St := ⟨(1, 0), 1, (m - 2, 1), 1⟩
def SC : St := ⟨(0, 0), 1, (0, 1), 1⟩
def T33 : St := ⟨(0, 0), 0, (0, 0), 1⟩
def wide (m n : ℕ) : St := if n % 2 = 0 then SA else SB m
def s0 (m n : ℕ) : St :=
  if m = 3 ∧ n = 3 then T33 else if m = 2 then SC else if n = 2 then sigS 2 m SC
  else if n = 3 then sigS 3 m (wide 3 m) else wide m n
def twoColStop : GridAlgo where
  robots := 2
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := Rw v.own (twc v.own v.self) (fun j => cl (v.nb j))
  start m n := toC (s0 m n)
lemma stepC_world (m n : ℕ) (σ : Fin twoColStop.robots → Dir → Dir) (c : GConfig 2 2)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ j, nbhdG m n c (c i).pos (σ i j) = canonR (nbhdG m n c (c i).pos) j) :
    stepC twoColStop m n σ c = wstep m n c                                    -- proved
theorem runC_iter (m n : ℕ) (σ : ℕ → Fin twoColStop.robots → Dir → Dir)
    (hσ : AdmissibleC twoColStop m n σ) :
    ∀ t, runC twoColStop m n σ t = toC ((nextS m n)^[t] (s0 m n))             -- proved
theorem solvesC_of_halts (m n : ℕ) (hon : OnG m n (s0 m n))
    (h : Halts m n (s0 m n) (fun v => v.1 < m ∧ v.2 < n)) : SolvesC twoColStop m n   -- proved
theorem s0_on (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) : OnG m n (s0 m n)  -- to prove
theorem s0_halts (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    Halts m n (s0 m n) (fun v => v.1 < m ∧ v.2 < n)                           -- to prove
theorem twoColStop_solves (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    SolvesC twoColStop m n :=
  solvesC_of_halts m n (s0_on m n h) (s0_halts m n h)                         -- proved
```

(`SA … s0` must be defined before `twoColStop`; in `interface.lean` they are in the first
file.) `s0_halts`: the five cases of Section 4.7, as `good` in the template's Solves file: for
`n = 2`, `halts_mono (halts_sigma (A := 2) (B := m) onG_SC (halts_two (n := m) _)) …` where a
node `v` of the `m × 2` grid is `sig 2 m (v.2, m - 1 - v.1)`; for `n = 3`,
`halts_sigma (A := 3) (B := m)` of `halts_wide (m := 3) (n := m)`. `s0_on`: unfold, `omega`,
`onG_sig`.

### 5.6 File `Survey/ExplorationLuminous/GridStopChiralityRefute.lean` (about 60 lines) — the rows

Proved in `interface.lean` from `twoColStop_solves` (copy as they are):

```lean
theorem two_colours_stop_chirality :
    Claim model_grid_fsync_stop_chirality (Bound.exact 2) (Bound.atMost (fun _ => 2))
      Bound.finite Bound.finite :=
  ⟨twoColStop, fun _ => rfl, fun _ => le_refl 2, trivial, trivial,
    ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩, fun w _ => twoColStop_solves w.1.1 w.1.2 w.2⟩

theorem not_lb_colours_stop_chirality :
    ¬ Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions := by
  intro h
  apply h
  exact ⟨twoColStop, fun _ => rfl, fun _ => le_refl 2, trivial, trivial,
    ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial, trivial⟩,
    fun w _ _ => twoColStop_solves w.1.1 w.1.2 w.2⟩

theorem not_optimal_colours_stop_chirality :
    ¬ Claims.exploration_luminous.obligation_optimal_colours_grid_fsync_stop_chirality
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions :=
  fun h => not_lb_colours_stop_chirality h.2
```

The first conjunct of the optimality row (three colours suffice) stays proved
(`GridTwoChiralityRows.obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0`). As for the
perpetual rows, the two statuses become "NEGATION PROVED", with `two_colours_stop_chirality`
as the positive statement.

**Estimated length**: about 2 300 lines in six files (the template is 3 086 lines for a longer
run with more turns). The risky parts are `st_walkN` (four cases, two robots each) and the
bookkeeping of the coverage sets; neither needs an idea that the template does not contain.

## 6. Computer checks

Total computation of both sessions' recorded runs: about 3 CPU-minutes on one core (of which
120 s is one search that hit its time limit and found nothing, Section 6.1).

### 6.1 The search that completed the table (`term_search.c`)

What it enumerates: a **lazy depth-first search for one table**. Views are the 42 relational
views of two robots (open/side/corner; alone, tower, or the other robot on a neighbour; the two
colours), with the restriction that at the two symmetric views (alone or tower on an open node)
the robot may only change its colour. For each grid of a list, in order, it tries every start
of a candidate set and simulates; when the run meets a view with no action yet, it branches on
the actions of that view (2 colours × the moves of the view); a run that reaches a state that
does not change counts as a success if every node was occupied; a run longer than
`3(m+n)² + 40` rounds counts as a failure. It stops at the **first** table that succeeds on all
the grids of the list. It is a search for a witness: it enumerates nothing exhaustively, and a
failure of it would prove nothing.

Runs of the second session (25 views fixed to `v1`, file `v1_fix.txt`; starts: both robots on
any nodes, any colours — `BLOCK=30`):

* grids `2×3`, `2×4`, `2×5`, `2×6`, `3×3`, each alone: a completion found in < 0.1 s each;
* grids `2×3 … 2×8` together: found (runs quadratic in `n`);
* grids `2×3 … 2×12, 3×3` in this order: **time limit (120 s)**, nothing found (the search had
  committed to a completion for the two-row grids that fails on `3×3`, and backtracks
  chronologically);
* grids `3×3, 2×3 … 2×12` in this order: found in 0.4 s — the table `v2.py` (runs of `5n − 3`
  rounds on two rows).

### 6.2 Checks of the table and of the proof

* `python v2.py 30`: the designated start explores and stops on every grid with sides `2 … 30`
  (2 × 2 excluded); all 37 views are used, no view outside the table occurs.
* `python check_phases.py 16`: **every statement of Section 4** — (P1), (P2), (N1), the closed
  form of the walkers and the distance `≥ 3`, (N3), (N4), Lemma North with its coverage, Lemma
  South with its coverage, (F1)–(F3), the cycle, Lemma Main with its coverage for every odd
  `x`, (A1)–(A6) and the prelude A, (B1), (B2) and the prelude B, (C0)–(C11) and the time
  `5n − 3` — on every grid with `3 ≤ m ≤ 16`, `4 ≤ n ≤ 16`, on two rows for `3 ≤ n ≤ 47`; and
  the run from the designated start (with the quarter turn `sig` of the library for two and
  three columns) on every grid with sides `2 … 32`. Output: "all checks passed: 52480 checks".
* `python model_check.py 14`: an **independent implementation of the Lean model's view** (own
  colour, content of the own node, least rotated copy of the neighbourhood; the rule computed on
  that canonical copy only; the move read through **every** rotation that realises it) agrees
  with the simulator at every round of every run on the grids with sides `2 … 14` (17 677
  rounds; 330 robot-rounds have more than one admissible rotation — the robot alone on an open
  node in class B — and the robot stays in all of them).
* `lake env lean search/grid-two-colour-lower/interface.lean` (7 s): the Lean definitions of
  Section 5 compile against the model; `Rw_rot4` (frame independence, towers included) is
  proved by the kernel; the glue to `runC`/`SolvesC` and the three row terms are proved; and
  three `#eval` print `true`: (i) every one-round equation stated in Sections 5.2–5.4, with the
  **Lean** `nextS`, for `3 ≤ m ≤ 9`, `4 ≤ n ≤ 11` and every value of its parameters, together
  with `tour_north` and `tour_south` as iterates; (ii) the same for the two-row equations,
  `3 ≤ n ≤ 14`; (iii) the fixed point of the `3 × 3` run. (An earlier scratch run evaluated the
  Lean `nextS` from the Lean `s0` on every grid with sides `2 … 12` and on `13×14`, `14×13`,
  `17×3`, `18×3`, `19×2`: stops, every node occupied.)

What is machine-checked is therefore: the algorithm on all grids up to 32 × 32, each lemma on
small sizes, the frame independence for all views, and the Lean statements' well-formedness.
What rests on the paper proof alone is the extension of each lemma to all sizes; each is a
one-round reading of the table, the closed form of two walkers, or an induction on the column.

## 7. Caveats

* **Not yet proved in Lean.** The rows stay as they are until the port is done; the report
  refutes them on paper, with the checks of Section 6.
* **Towers.** The algorithm uses towers: once on a wall in class A (rounds (A5), (A6)), on two
  rows, and at the start of the 3 × 3 grid. The model allows them, and so does
  [Nagahama2022Grid] (§2.2: a configuration records, for each node, "the multiset of colors of
  robots on" it; the survey records "towers allowed" for its results). In the *exclusive*
  model of [Bramas2023Chirality] this table is not an algorithm. No run ever swaps two robots
  on an edge, and class B (odd width, at least 5 columns and 3 rows) has no tower at all
  (checked on `3 ≤ m ≤ 19`, odd `5 ≤ n ≤ 25`; class A has exactly one round with a tower);
  whether an exclusive two-colour terminating algorithm exists for every grid was not
  investigated.
* **The start depends on the grid**: on the parity of the number of columns, on `m` in class B
  (the second robot starts on the row `m − 2`), and on the thin cases. The model's
  `start : ∀ m n, …` and the definition of [Nagahama2022Grid] ("there exists an initial
  configuration") allow it; [Nagahama2022Grid]'s own algorithms use one formation in a corner
  for every size, and [Bramas2023Chirality] asks for locally defined starts. A start that does
  not depend on the size was not looked for. (In class B the walker could start anywhere on the
  west wall above the row `m − 2` and the other robot must be on `(m−2, 1)`; the dependence on
  `m` could be removed only by another prelude.)
* **Common chirality is used**: the rule distinguishes clockwise from counterclockwise
  everywhere. Nothing here bears on the rows without chirality (`grid-fsync-stop`, where three
  robots are optimal by `proof/grid-two-robots.md`).
* **Running time** is `Θ(n (m + n))` rounds on wide grids — not the `O(mn)` of a sweep.
* The first session's notes on how `v1.py` was derived were lost with it; nothing in the proof
  depends on them (the table is checked as it stands).
* The entry of Table 1 of [Nagahama2022Grid] is contradicted here for FSYNC only; for
  SSYNC/ASYNC their own Section 3 proves that three robots are necessary with φ = 1.

## 8. What remains open

* The port of Section 5 (about 2 300 lines), after which both rows read NEGATION PROVED.
* The exact colour complexity of two robots in this model: two colours suffice (here); that
  **one** colour does not suffice is not proved in this model (two robots of one colour in a
  tower on an open node behave as one robot, which fails by `one_robot_not_stop_C`, but two
  oblivious robots that are not in a tower need their own argument — Theorem 2 of
  [Bramas2023Chirality] is for perpetual exclusive exploration).
* An exclusive (tower-free) terminating algorithm with two robots and two colours, and one
  whose start does not depend on the size of the grid.
* The neighbouring rows that cite the same theorem through [Nagahama2022Grid] should be
  re-examined with this in mind: the φ = 2 terminating rows (`…_stop_chirality_phi2_1`,
  "colours ≥ 2") rest on Theorem 2, not Theorem 3, and are not affected by this report.
