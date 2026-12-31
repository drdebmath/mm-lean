# Grids, FSYNC, terminating, chirality, φ = 1: two robots, two colours, ONE start for every grid

Follow-up of `proof/grid-two-colour-chirality-lower.md` (the *earlier report*). Files of this
report: this file; `search/grid-two-colour-fixed-start/`. Written 10 Nov 2026.

## 0. Verdict

**Outcome (a): two robots with two colours explore every admitted grid and stop, from ONE start
that is the same on every grid.**

* The start is `S* = ⟨(0,0), colour 0; (0,1), colour 1⟩`: one robot on the north-west corner,
  the other on its east neighbour. The same constants on every grid, the grids with two rows and
  with two columns included; no tower in the start. It is the formation of the two-robot,
  three-colour algorithm of [Nagahama2022Grid] (§4.2.5, Algorithm 3: "Initial configuration
  `{(v0,0, {G}), (v0,1, {W})}`").
* The rule is a table of 26 views (Section 4.1): the main cycle of the earlier report, a new
  ending that visits three walls whatever the parity of the number of columns, and three entries
  for the grids with two rows or two columns.
* The proof for all sizes is in Section 4: every round is read off the table; the inductions are
  on the column of the pair. Every one-round statement, every lemma and the theorem were
  evaluated by machine on small sizes, in Python and with the Lean definitions (Section 5); the
  theorem itself on every grid with sides up to 48.
* So the refutation of the earlier report is **not** an artefact of the freedom
  `start : ∀ m n, …` of the model: the survey's entry "three colours for two robots" (Table 1 of
  [Nagahama2022Grid], from Theorem 3 of [Bramas2023Chirality]) is false also in the reading
  "one formation in a corner, the same for every grid, and the robots do not know the size".
* Not proved in Lean (a typechecked interface with the statements is in
  `search/grid-two-colour-fixed-start/interface.lean`). Confidence that the statement is true:
  **high** (about 97%); the residual risk is a slip in the paper proof for sizes beyond those
  checked by machine.

## 1. The model, and what "a start that does not depend on the size" means

The model is `model_grid_fsync_stop_chirality` (`Survey/ExplorationLuminous/Models.lean`,
`Assemble/LuminousGridVariants.assembleChirality`), exactly as unfolded in Section 1 of the
earlier report: two robots, lights with two colours, FSYNC, visibility 1, common chirality (the
view is the least copy of the neighbourhood under the four rotations, no reflection), towers
allowed, a move into a wall leaves the robot where it is; admitted grids
`(2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)` (`m` rows, `n` columns; every grid with both sides at least
2 except 2 × 2); the goal `SolvesC alg m n`: the start is on the grid, and for every admissible
scheduler the configuration is eventually constant and every node is occupied at some round
before that.

In the model an algorithm carries `start : ∀ m n, GConfig colours robots`, an arbitrary function
of the size. The earlier report used that freedom (the parity of `n`, the row `m − 2`, the thin
cases). Here the start is restricted:

> **Fixed start.** There is one configuration `c₀` (two nodes and two colours, given by
> constants) such that `alg.start m n = c₀` for **every** `m` and `n`.

Since `c₀` must be on every admitted grid, and the grids `2 × n` and `m × 2` are admitted, both
robots of `c₀` are in the block of the four nodes `(0,0), (0,1), (1,0), (1,1)` at the north-west
corner. This is the strongest reading: the same constants on every grid, including the grids
with two rows and the grids with two columns (no "turn the grid first").

A weaker reading would allow the formation to be turned with the grid (as §6.2 of
[Bramas2023Chirality] does for its grids `∗ × 4`); the result below does not need it.

## 2. Literature: how the two sources define the initial configuration

Local copies in `../MobilityMatters/papers`, read with `pdftotext`.

### 2.1 [Nagahama2022Grid] — Nagahama, Ooshita, Inoue, IJNC 12(1), 2022 (`Nagahama2022Grid.pdf`)

* **§2.3 "Execution and problem"** (the definition): "An algorithm A solves problem P from
  initial configuration C0 if any execution from C0 solves P. We simply say an algorithm A
  solves problem P if there exists an initial configuration C0 such that A solves P from C0."
  The quantifier is inside one grid: the definition does not say whether `C0` may depend on the
  grid. Read literally it is **per grid** (a configuration is a configuration of a given grid),
  which is what the model's `start : ∀ m n, …` formalises.
* **§1 (contributions)**: "Every proposed algorithm starts from a designated initial
  configuration such that all robots form a designated formation on one of four corners."
* **Each of the eleven algorithms** is given with one line "Initial configuration" written with
  constants, for all grids `m × n` with `m ≥ 2`, `n ≥ 3` ("We give a terminating exploration
  algorithm for m × n grids (m ≥ 2, n ≥ 3)"). §4.2.5, Algorithm 3 (FSYNC, φ = 1, three colours,
  chirality, two robots — the algorithm behind "three colours for two robots"): "Initial
  configuration `{(v0,0, {G}), (v0,1, {W})}`". §4.2.7, Algorithm 5 (FSYNC, φ = 1, two colours,
  chirality, three robots): "Initial configuration `{(v0,0, {G}), (v0,1, {G}), (v1,0, {W})}`".
  The others are of the same kind, all inside the nodes `v0,0, v0,1, v0,2, v1,0, v1,1`. So
  **their algorithms use one formation in the north-west corner, the same for every grid**, and
  the start `S*` of this report is the formation of their Algorithm 3 with two colours instead of
  three.
* **§5 (conclusion)**: "Another interesting problem is to allow more general initial
  configurations so that robots can start exploration inside a grid."
* The lower bound of the row is not proved there: "Other lower bounds in Table 1 are given by
  Bramas et al. [5]. They are originally given as impossibility results for the perpetual
  exploration, however they still hold for the terminating exploration. This is because Bramas
  et al. prove that, if the number of robots is smaller in each assumption, robots cannot visit
  some nodes." (§1)

### 2.2 [Bramas2023Chirality] — Bramas, Lafourcade, Devismes, TCS 2023 (`Bramas2023Chirality.pdf`)

* **§2.3 "Algorithm"**: "An algorithm A is a tuple (Cl, Init, T) where Cl is the set of possible
  colors, Init is a mapping from any considered grid to a non-empty set of initial
  configurations in that grid, and T is the transition function". Footnote 2: "Since a
  configuration depends on the size of the grid where robots are deployed, Init maps each
  considered grid to a set of configurations in that grid from which the algorithm can start."
  And: "allowing arbitrary initial configurations would make the problem unsolvable in general
  […] hence our choice of having a set Init(G) of allowed initial configurations for each
  considered grid G." So the definition is **per grid**, explicitly: `Init` is any function of
  the grid.
* **§2.4**: an algorithm solves PFGE "if for every finite grid G = (V, E) with at least n lines
  and n columns and every initial configuration C0 ∈ Init(G), we have every execution of A in G
  starting from C0 that achieves the PFGE."
* **§2.7 "Locally-defined Initial Configurations"**: "In a given grid, the set of possible
  initial configurations of an algorithm can be reduced to a singleton. In such a case, the
  scalability and flexibility of the algorithm is weak. To be more general, we propose
  algorithms with locally-defined sets of initial configurations. Configurations in a
  locally-defined set of initial configurations are defined by colors and relative positions of
  the robots only. Hence, every two possible initial configurations are equal up to a
  translation applied to all robot positions and for a given grid, the set of all possible
  initial configurations is closed by such translations." (Also §1.2: "Unless otherwise stated,
  all algorithms proposed in this paper have a locally-defined set of initial configurations.")
  This is a property of **their algorithms**, not a hypothesis of the impossibility results.
* **The impossibility results quantify over every `Init`.** Lemma 1 (§3) takes an arbitrary
  algorithm `(Cl, Init, T)` that solves PFGE and adds to `Init(G)` a configuration reached by
  the run, with a robot on a chosen node; Theorem 3 then starts from a configuration with a
  robot in the centre of a large grid. Lemma 1 uses that the exploration is **perpetual** ("any
  configuration reached during an execution of a PFGE algorithm can be added as a possible
  initial configuration without compromising its correctness", §2.4); it is false for
  terminating exploration, where the run from a reached configuration need not visit what was
  visited before.
* **§6 (terminating variants)** uses size-dependent starts itself: §6.2, Figure 33, has
  "(a) Initial configuration for grids of size at least 5 × 5, (b) Initial configuration for
  grids of size 4 × ∗, (c) Initial configuration for grids of size ∗ × 4", and "For grids of
  size 4 × ∗ we limit the set of initial configurations to the ones where the robots are located
  at the top-right corner […] (and we rotate the initial configuration by an angle π/2 in grids
  of size ∗ × 4". §6.1 (two robots, seven colours, terminating): "The initial configuration is
  the same as previously except that the follower initially has State F0."

### 2.3 Table and verdict

| paper | definition of the start | what its own algorithms use | bearing on the question |
|---|---|---|---|
| [Nagahama2022Grid] | §2.3: "there exists an initial configuration C0" — stated for one grid; nothing forbids a dependence on the size | one formation of constants in the corner `v0,0`, the same for every `m × n` with `m ≥ 2`, `n ≥ 3` | the survey's row is the entry of its Table 1; the natural reading of the entry is the reading of its algorithms: **a fixed corner formation** |
| [Bramas2023Chirality] | §2.3: `Init` maps each grid to a non-empty set of configurations of that grid — per grid, explicitly | locally defined sets (§2.7); in §6.2, starts that depend on the size class | its Theorem 3 claims impossibility for **every** `Init`, hence in particular for fixed starts; it is about perpetual exclusive exploration and its proof has a gap (earlier report, Section 2) |
| earlier report (`proof/grid-two-colour-chirality-lower.md`) | the model's `start : ∀ m n, …` | starts that depend on the parity of `n`, on `m`, and on the thin cases | refutes the row in the per-grid reading only |
| this report | the same model, start restricted to a constant | `S* = ⟨(0,0), 0; (0,1), 1⟩` on every grid | refutes the row in **both** readings |

**Which reading is the survey's claim about?** The claim is the entry of Table 1 of
[Nagahama2022Grid], whose definition is per grid and whose algorithms use a fixed corner
formation; the bound it imports is stated for arbitrary `Init`. Whichever reading is taken, the
claim "two robots with two colours cannot explore every grid and stop" is false: the earlier
report refutes the per-grid reading, this report the fixed-start reading, which is the stronger
refutation (a fixed start is in particular a start per grid).

**Other literature.** The table of the earlier report (its Section 2) covers the related papers
([Rauch2021Chirality], [Bramas2026AsyncGrid], [Bramas2026Grey], Ooshita–Tixeuil on rings) and
the search for errata; nothing there concerns the start. Two more web searches were made for
this report (10 Nov 2026, standard and extended mode: "terminating grid exploration myopic
luminous robots two robots two colors common chirality"; the same with 2024–2026 and "initial
configuration corner"): no paper gives a two-robot two-colour terminating algorithm for grids,
with any kind of start, and none corrects the entry of Table 1.

**Verdict.** A two-robot, two-colour terminating algorithm with a fixed corner start is not in
the literature; the two papers that discuss the case assert that it cannot exist. That it is
new: confidence high (about 90%), the same as for the earlier report.

**Not accessed.** As in the earlier report: the publishers' pages (an erratum could exist there
without being indexed), the "cited by" lists entry by entry, the IPDPS-workshop version of
[Nagahama2022Grid]; and the complementary material [26] of [Bramas2023Chirality] (the simulation
files of its §6.2).

## 3. Method

1. The earlier report's table has a *main cycle* that works on every grid with at least three
   rows and four columns once the pair is in a state `Dn 1 x` or `Up (m−2) x`: the pair crosses
   the grid, splits on the wall, the two robots walk to the two corners and come back, meet at
   the mirror place, shift by one node and leave the wall. One cycle moves the pair by two
   columns. The run ends when the pair leaves a wall next to a side wall and slides along it into
   a corner. Which corner (south-east or north-west) depends on the parity of the number of
   columns, and **the column along the opposite side wall is not visited by the cycle**. That is
   the only reason why the earlier starts depend on the size: the prelude had to visit the column
   that the ending would miss.
2. A prelude that visits both side walls before the cycle starts was tried on paper and
   abandoned. The obstacle: the rule is invariant under the four rotations, so a formation that
   turns two corners "in the same way" turns all four and goes round for ever; to visit two
   opposite walls the prelude needs two different kinds of travelling formations, and the 13
   entries of the main cycle leave little room for them (for instance a pair "wall robot 1, open
   robot 1" that arrives in a corner is sent back by the entries of the leave (N4)). This is a
   remark on the design, not a theorem.
3. So the repair was put **at the end** instead: the last slide along a side wall no longer stops
   in the corner. The pair slides along the wall with colours `1, 0`; in the corner the two
   robots become two walkers with colour `0`, two nodes apart, on the next wall; the first
   bounces in the next corner and meets the second in a tower; the tower turns into a pair with
   colours `0, 0` that slides along the third wall and stops in the third corner. This *epilogue*
   visits three walls, whatever the parity. The start can then be the simplest possible one: the
   two robots on the corner `(0,0)` and its neighbour `(0,1)`.
4. The 13 entries of the earlier table that the main cycle uses were kept, the entries of the
   epilogue were written by hand (some coincide with entries of the earlier table), and three
   more entries (the two towers in a corner, and the corner view "own 1, other 0 on the ccw
   neighbour") were chosen by hand for the grids with two rows or two columns. No search was
   needed: the first table written passed every check. The table has 26 entries.
5. The run was then proved for all sizes phase by phase (Section 4), and every one-round
   statement of the proof was evaluated by machine on small sizes (Section 5).

## 4. The result: one table, one start, every admitted grid

### 4.1 The rule (26 views)

Notation as in the earlier report. Two robots; colours `0` and `1`. A node is **open** (no
wall), a **side** (one wall) or a **corner** (two walls). The rule is written relative to the
walls and to the other robot:

* **side**: the frame with the wall *up*; *right* is clockwise along the boundary (east on the
  north wall, south on the east wall, west on the south wall, north on the west wall), *left* is
  counterclockwise, *down* is away from the wall;
* **corner**: the *cw* neighbour is the next node clockwise along the boundary (north-west
  corner: east; north-east: south; south-east: west; south-west: north), the *ccw* neighbour is
  the other one;
* **open**: `p` is the direction of the other robot, `p+1`, `p+2`, `p+3` are `p` turned clockwise
  by one, two, three quarters.

An action is (new colour, move). "own a, other b" is the robot's colour and the other robot's.
**A dash means: stay and keep the colour** (these views never occur in the runs below).

**Open node.**

| view | own 0, other 0 | own 0, other 1 | own 1, other 0 | own 1, other 1 |
|---|---|---|---|---|
| other robot on the neighbour `p` | (0, `p+1`) | (0, `p+1`) | (1, `p+3`) | — |

Alone on an open node, or in a tower on an open node: stay, keep the colour. (These are the only
views with a rotational symmetry, so the scheduler never has an effective choice. Alone with
colour `0` occurs, for one round, in the epilogue.)

**Side node** (one wall).

| view | own 0, other 0 | own 0, other 1 | own 1, other 0 | own 1, other 1 |
|---|---|---|---|---|
| tower | — | (0, down) | (1, right) | — |
| other robot below | (0, right) | — | (1, right) | — |
| other robot on the left | (0, stay) | (0, right) | (1, right) | (1, down) |
| other robot on the right | — | (1, right) | (1, left) | (0, down) |

Alone on a side: colour `0`: (0, right); colour `1`: (1, left). So a robot alone on a wall walks
along it, clockwise with colour `0`, counterclockwise with colour `1`.

**Corner.**

| view | own 0, other 0 | own 0, other 1 | own 1, other 0 | own 1, other 1 |
|---|---|---|---|---|
| tower | — | (0, stay) | (1, stay) | — |
| other robot on the cw neighbour | (0, stay) | (1, cw) | (1, stay) | — |
| other robot on the ccw neighbour | — | — | (0, cw) | (1, cw) |

Alone in a corner: colour `0`: (1, ccw); colour `1`: (0, cw). So a walker that reaches the corner
it was walking to turns back and changes its colour.

The 26 entries are: 4 on an open node (alone with colour `0`, and three with a neighbour), 13 on
a side, 9 in a corner. In the codes of `search/grid-two-colour-fixed-start/v3.py`:
`wt,rel,own,other,colour,move` with `wt` 0 open / 1 side / 2 corner; `rel` 0 alone, 1 tower,
open 2 = neighbour, side 2 below / 3 left / 4 right, corner 2 cw / 3 ccw; move: open 1..4 =
`p … p+3`, side 1 right / 2 down / 3 left, corner 1 cw / 2 ccw, 0 stay.

Compared with the table `v2` of the earlier report (37 entries): 21 entries are the same, among
them the 13 used by its main cycle (P1, P2, N1–N4 and their half turns: the two open views with
colours `0, 1`; alone on a side and in a corner; on a side, other robot on the left `0,1`,
`1,0`, `1,1` and on the right `0,1`, `1,0`, `1,1`; in a corner, `1,1` on the ccw neighbour) and
the two of its terminal state; 4 entries are changed ("side, own 1, other 0 below" keeps the
colour `1`; "side, tower, own 0, other 1" goes down; "corner, tower, own 1, other 0" and
"corner, own 1, other 0 on the cw neighbour" stay); 12 entries are dropped; "alone on an open
node with colour 0: stay" is listed because the view occurs.

### 4.2 The start

A state is written `⟨node of robot 0, colour; node of robot 1, colour⟩`; rows are numbered
`0 … m−1` from the north, columns `0 … n−1` from the west.

> **The start, on every grid:** `S* = ⟨(0,0), 0; (0,1), 1⟩` — one robot with colour `0` on the
> north-west corner, one robot with colour `1` on its east neighbour.

No tower, both robots at distance at most 1 from the corner, and it is on every admitted grid
(`m ≥ 2`, `n ≥ 2`).

### 4.3 The pair in the open, and the two walls

Named states: `Dn r x = ⟨(r,x), 0; (r,x+1), 1⟩` (the pair going south), `Up r x = ⟨(r,x), 1;
(r,x+1), 0⟩` (the pair going north). Each line below is one round; the two views and the two
entries of the table are given. (P1)–(N4) and the two lemmas are those of the earlier report
(Section 4.3 there), with the same entries of the table; they are repeated because the
conditions on `m` are weaker here (`m ≥ 2` for the walls).

**(P1) `Dn r x → Dn (r+1) x`** for `m ≥ 3`, `1 ≤ r ≤ m−2`, `1 ≤ x ≤ n−3` (both nodes open).
Robot on `(r,x)`: open, own 0, other 1 at `p` = east: (0, `p+1` = south). Robot on `(r,x+1)`:
open, own 1, other 0 at `p` = west: (1, `p+3` = south).

**(P2) `Up r x → Up (r−1) x`** for `m ≥ 3`, `1 ≤ r ≤ m−2`, `1 ≤ x ≤ n−3`.
Robot on `(r,x)`: own 1, other 0 at east: (1, `p+3` = north). Robot on `(r,x+1)`: own 0,
other 1 at west: (0, `p+1` = north).

So, for `m ≥ 3` and `1 ≤ x ≤ n−3`, `Dn 1 x` reaches `Dn (m−1) x` in `m − 2` rounds and occupies
the columns `x, x+1` in the rows `1 … m−1`; `Up (m−2) x` reaches `Up 0 x` in `m − 2` rounds and
occupies the columns `x, x+1` in the rows `0 … m−2`. For `m = 2` there is nothing to do:
`Dn 1 x = Dn (m−1) x` and `Up (m−2) x = Up 0 x`.

**The north wall** (`m ≥ 2`, `n ≥ 3`; every node `(0,c)` with `1 ≤ c ≤ n−2` is a side whose
wall is the north one — also when `m = 2`, where the node below it is on the south wall but is a
node all the same). Right = east, left = west, down = south; the north-west corner has cw = east,
ccw = south; the north-east corner has cw = south, ccw = west.

**(N1) split: `Up 0 x → ⟨(0,x−1), 1; (0,x+2), 0⟩`** for `1 ≤ x ≤ n−3`.
Robot on `(0,x)`: side, own 1, other 0 on the right: (1, left). Robot on `(0,x+1)`: side, own 0,
other 1 on the left: (0, right).

**(N2) the walkers.** A robot alone on the row `0` moves by `Ln`:
`(y, 1) ↦ (y−1, 1)` if `y ≥ 1`; `(0, 1) ↦ (1, 0)` (corner, colour 1: (0, cw)); `(y, 0) ↦
(y+1, 0)` if `y ≤ n−2`; `(n−1, 0) ↦ (n−2, 1)` (corner, colour 0: (1, ccw)). For `k ≥ 1` rounds
after `Up 0 x` let

* `P(k) = (x−k, 1)` if `k ≤ x`, `(k−x, 0)` if `k > x`;
* `Q(k) = (x+1+k, 0)` if `x+1+k ≤ n−1`, `(2n−3−x−k, 1)` otherwise;

and `wN x k = ⟨(0, P(k)); (0, Q(k))⟩`. Then `wN x 1` is the state after the split, and
**`wN x k → wN x (k+1)` for `1 ≤ k ≤ n−3`**. Proof: `Ln P(k) = P(k+1)` and `Ln Q(k) = Q(k+1)`
by the definitions (at `k = x` the left robot is in the corner with colour `1`; at
`k = n−2−x` the right robot is in the corner with colour `0`), and each robot is alone, because
the other robot is on the same row and the columns differ by at least 3: the difference `Q − P`
is

* `2k + 1 ≥ 3` while `k ≤ min(x, n−2−x)`;
* `2x + 1 ≥ 3` while `x ≤ k ≤ n−2−x` (uses `x ≥ 1`);
* `2n − 3 − 2x ≥ 3` while `n−2−x ≤ k ≤ x` (uses `x ≤ n−3`);
* `2n − 3 − 2k ≥ 3` while `k ≥ max(x, n−2−x)` and `k ≤ n−3`.

At `k = n−2`: `P = (n−2−x, 0)` and `Q = (n−1−x, 1)`: the robots are adjacent again, at the
mirror image of the columns where they split, with `y = n−2−x ∈ [1, n−3]`. Between `k = 0` and
`k = n−2` the left robot occupies the columns `0 … x` and the right robot the columns
`x+1 … n−1`: the whole row `0`.

**(N3) shift: `⟨(0,y), 0; (0,y+1), 1⟩ → ⟨(0,y+1), 1; (0,y+2), 1⟩`** for `1 ≤ y ≤ n−3`.
Left robot: side, own 0, other 1 on the right: (1, right). Right robot: side, own 1, other 0
on the left: (1, right).

**(N4) leave: `⟨(0,z), 1; (0,z+1), 1⟩ → Dn 1 z`** for `1 ≤ z ≤ n−2`.
Left robot: side, own 1, other 1 on the right: (0, down). Right robot: if `z+1 ≤ n−2`, side,
own 1, other 1 on the left: (1, down); if `z+1 = n−1`, north-east corner, own 1, other 1 on the
ccw neighbour: (1, cw = south).

**Lemma North** (`m ≥ 2`, `n ≥ 4`). For `1 ≤ x ≤ n−3`: from `Up 0 x` the run reaches
`Dn 1 (n−1−x)` after `n` rounds (1 split, `n−3` walks, 1 shift, 1 leave), and occupies every node
of the row `0`.

**The half turn.** `ψ : (r, c) ↦ (m−1−r, n−1−c)` maps the grid onto itself, and the rule
commutes with it (it is defined from the walls and the other robot; Section 4.7). It exchanges
the two robots of a pair: `ψ (Dn r x) = Up (m−1−r) (n−2−x)`.

**Lemma South** (`m ≥ 2`, `n ≥ 4`). For `1 ≤ x ≤ n−3`: from `Dn (m−1) x` the run reaches
`Up (m−2) (n−3−x)` after `n` rounds and occupies every node of the row `m−1`. Proof:
`ψ (Dn (m−1) x) = Up 0 (n−2−x)` and `ψ (Dn 1 (x+1)) = Up (m−2) (n−3−x)`; apply Lemma North to
`n−2−x ∈ [1, n−3]`. (The last leave is the case `z+1 = n−1` of (N4) when `x = n−3`: the pair
leaves the south wall as `Up (m−2) 0`, next to the west wall.)

### 4.4 The last wall and the epilogue (`m ≥ 3`, `n ≥ 3`)

The pair `Dn r (n−2) = ⟨(r,n−2), 0; (r,n−1), 1⟩` has its second robot on the east wall. On the
east wall: right = south, left = north, down = west. On the south wall: right = west, left =
east, down = north; the south-east corner has cw = west, ccw = north; the south-west corner has
cw = north, ccw = east. On the west wall: right = north, down = east.

**(Q) slide: `Dn r (n−2) → Dn (r+1) (n−2)`** for `1 ≤ r ≤ m−2`.
Robot on `(r,n−2)`: open (`1 ≤ n−2 ≤ n−2`, `1 ≤ r ≤ m−2`), own 0, other 1 at `p` = east:
(0, `p+1` = south). Robot on `(r,n−1)`: side (east wall), own 1, other 0 below: (1, right =
south).

**(E1) `Dn (m−1) (n−2) → ⟨(m−1,n−3), 0; (m−1,n−1), 1⟩`.**
Robot on `(m−1,n−2)`: side (south wall; `1 ≤ n−2`), own 0, other 1 on the left (east):
(0, right = west). Robot on `(m−1,n−1)`: south-east corner, own 1, other 0 on the cw neighbour:
(1, stay).

**(E2) `⟨(m−1,n−3), 0; (m−1,n−1), 1⟩ → Wk (n−4)`** if `n ≥ 4`, where
`Wk j = ⟨(m−1,j), 0; (m−1,j+2), 0⟩`; and **`→ TW`** if `n = 3`, where
`TW = ⟨(m−1,1), 1; (m−1,1), 0⟩`.
The two robots are two columns apart on the same row, so each is alone. Second robot:
south-east corner, alone, colour 1: (0, cw = west). First robot, `n ≥ 4`: side (`1 ≤ n−3`),
alone, colour 0: (0, right = west). First robot, `n = 3`: it is on `(m−1,0)`, the south-west
corner, alone, colour 0: (1, ccw = east).

**(E3) `Wk j → Wk (j−1)`** for `1 ≤ j ≤ n−4`: both robots on a side (`1 ≤ j`, `j+2 ≤ n−2`),
alone, colour 0: (0, right = west).

**(E4) `Wk 0 → TW`** (`n ≥ 4`): robot on `(m−1,0)`: south-west corner, alone, colour 0:
(1, ccw = east); robot on `(m−1,2)`: side (`2 ≤ n−2`), alone, colour 0: (0, right = west). A
**tower** on `(m−1,1)`, with colours `1` (the robot that bounced) and `0`.

So `Dn (m−1) (n−2)` reaches `TW` after `n − 1` rounds, and the two robots occupy the whole row
`m−1`. This holds for `m ≥ 2` (only the south wall is used).

**(E5) `TW → ⟨(m−1,0), 1; (m−2,1), 0⟩`**: tower on a side (`(m−1,1)` with `1 ≤ n−2`). The robot
with colour 1 (other 0): (1, right = west). The robot with colour 0 (other 1): (0, down =
north). This holds for `m ≥ 2`.

**(E6) `⟨(m−1,0), 1; (m−2,1), 0⟩ → Rt (m−2)`**, where `Rt r = ⟨(r,0), 0; (r,1), 0⟩`. The two
nodes are not neighbours. Robot on `(m−1,0)`: south-west corner, alone, colour 1: (0, cw =
north). Robot on `(m−2,1)`: open (`m−2 ≥ 1`, `1 ≤ n−2`), alone, colour 0: stay.

**(E7) `Rt r → Rt (r−1)`** for `1 ≤ r ≤ m−2`. Robot on `(r,0)`: side (west wall), own 0, other
0 below: (0, right = north). Robot on `(r,1)`: open, own 0, other 0 at `p` = west:
(0, `p+1` = north).

**(E8) `Rt 0` is terminal.** Robot on `(0,0)`: north-west corner, own 0, other 0 on the cw
neighbour: (0, stay). Robot on `(0,1)`: side (north wall; `1 ≤ n−2`), own 0, other 0 on the
left: (0, stay).

**Lemma Last** (`m ≥ 3`, `n ≥ 3`). From `Dn 1 (n−2)` the run stops in `Rt 0` after
`2m + n − 3` rounds, and occupies: the columns `n−2` and `n−1` in the rows `1 … m−1`; the whole
row `m−1`; the whole column `0`; the column `1` in the rows `0 … m−2`.
Proof: (Q) `m−2` times, (E1)–(E4) `n−1` rounds, (E5), (E6), (E7) `m−2` times, (E8). ∎

**Lemma Last, half turn.** From `Up (m−2) 0 = ψ (Dn 1 (n−2))` the run stops in `ψ (Rt 0) =
⟨(m−1,n−1), 0; (m−1,n−2), 0⟩` after `2m + n − 3` rounds, and occupies: the columns `0` and `1`
in the rows `0 … m−2`; the whole row `0`; the whole column `n−1`; the column `n−2` in the rows
`1 … m−1`.

### 4.5 The main statement (`m ≥ 3`, `n ≥ 3`)

**Lemma Main.** Let `m ≥ 3`, `n ≥ 3`, `1 ≤ x ≤ n−2`. From `Dn 1 x` the run stops, and it
occupies:
1. every node `(r, c)` with `1 ≤ r ≤ m−1` and `x ≤ c ≤ n−2`;
2. the whole row `m−1`;
3. the columns `0` and `n−1` in the rows `1 … m−1`;
4. if `x ≤ n−3`, the whole row `0`.

Proof, by induction on `n − 2 − x`.
* `x = n−2`: Lemma Last. It gives the column `n−2` in the rows `1 … m−1` (1), the row `m−1`
  (2), the column `0` and the column `n−1` in the rows `1 … m−1` (3).
* `x = n−3` (so `n ≥ 4`): (P1) to `Dn (m−1) (n−3)` (columns `n−3`, `n−2`, rows `1 … m−1`: 1);
  Lemma South with `x = n−3` to `Up (m−2) 0` (row `m−1`: 2, and the node `(m−1,0)`); Lemma
  Last, half turn (the column `0` in the rows `0 … m−2`, the column `n−1`: 3; the row `0`: 4).
* `x ≤ n−4` (so `n ≥ 5`): (P1) to `Dn (m−1) x` (columns `x`, `x+1`, rows `1 … m−1`); Lemma
  South to `Up (m−2) (n−3−x)` (row `m−1`), with `1 ≤ n−3−x ≤ n−4`; (P2) to `Up 0 (n−3−x)`;
  Lemma North to `Dn 1 (n−1−(n−3−x)) = Dn 1 (x+2)` (row `0`), with `x+2 ≤ n−2`; the induction
  hypothesis for `x+2` gives the stop, the columns `x+2 … n−2` in the rows `1 … m−1`, and (3).
  ∎

One cycle `Dn 1 x → Dn 1 (x+2)` lasts `2(m + n − 2)` rounds.

**(S1) `S* → ⟨(0,1), 1; (0,2), 1⟩`** for `n ≥ 3` (and `m ≥ 2`). Robot on `(0,0)`: north-west
corner, own 0, other 1 on the cw neighbour: (1, cw = east). Robot on `(0,1)`: side (north wall,
`1 ≤ n−2`), own 1, other 0 on the left: (1, right = east).

**Theorem W.** For `m ≥ 3` and `n ≥ 3`, from `S*` the run stops and every node is occupied.

Proof. (S1), then (N4) with `z = 1 ≤ n−2`: the run is in `Dn 1 1` after two rounds, having
occupied `(0,0)`, `(0,1)`, `(0,2)`. Lemma Main with `x = 1 ≤ n−2`: the run stops. Occupied: the
rows `1 … m−1` in the columns `1 … n−2` (1) and in the columns `0` and `n−1` (3); the row `0`
by (4) if `n ≥ 4`, and by the first two states if `n = 3`. That is every node. ∎

The final state is `Rt 0` (the pair on `(0,0)`, `(0,1)`) if `n` is odd and `ψ (Rt 0)` (the pair
on `(m−1,n−1)`, `(m−1,n−2)`) if `n` is even; the run lasts
`2 + 2(m+n−2)·⌊(n−3)/2⌋ + (2m+n−3)` rounds, plus `m − 2 + n` if `n` is even: `Θ(n(m+n))`.

### 4.6 Two rows (`m = 2`, `n ≥ 3`) and two columns (`n = 2`, `m ≥ 3`)

**Two rows.** Every node is on a wall; the row `0` is the north wall and the row `1` the south
wall. (S1), (N1)–(N4), Lemma North, Lemma South and (E1)–(E5) hold with `m = 2` as stated (they
only use nodes of one wall, and the robots' views there do not depend on what is behind an
empty neighbour). The corners: north-west cw = east, ccw = south; north-east cw = south, ccw =
west; south-east cw = west, ccw = north; south-west cw = north, ccw = east.

After (E5) with `m = 2` the state is `⟨(1,0), 1; (0,1), 0⟩`. For `t ≥ 0` let
* `X(t)` = "on `(1,0)` with colour `1`" if `t` is even, "on `(0,0)` with colour `0`" if `t` is
  odd;
* `Y(t)` = "on `(0,1+t)` with colour `0`" if `t ≤ n−2`, "on `(0,2n−3−t)` with colour `1`" if
  `n−1 ≤ t ≤ 2n−4`;

and `K t = ⟨X(t); Y(t)⟩`, so that `K 0` is the state after (E5).

**(T6) `K t → K (t+1)`** for `0 ≤ t ≤ 2n−5`. The first robot: alone in the south-west corner
with colour 1: (0, cw = north); alone in the north-west corner with colour 0: (1, ccw = south).
The second robot: alone on a side of the north wall with colour 0: east; alone in the north-east
corner with colour 0 (at `t = n−2`): (1, ccw = west), which is `Y(n−1)`; alone on a side with
colour 1: west. They are alone: the second robot is on the row `0` on a column `≥ 1`; it is a
neighbour of the first only if it is on `(0,1)` while the first is on `(0,0)`; it is on `(0,1)`
only at `t = 0` and `t = 2n−4`, both even, when the first robot is on `(1,0)`.

**(T7) `K (2n−4) = ⟨(1,0), 1; (0,1), 1⟩ → ⟨(0,0), 0; (0,0), 1⟩`**: south-west corner, alone,
colour 1: (0, cw = north); side, alone, colour 1: (1, left = west). A tower in the north-west
corner.

**(T8) The tower `⟨(0,0), 0; (0,0), 1⟩` is terminal**: tower in a corner, own 0, other 1:
(0, stay); own 1, other 0: (1, stay).

**Lemma Last2** (`m = 2`, `n ≥ 3`). From `Dn 1 (n−2)` the run stops after `3n − 3` rounds in the
tower `⟨(0,0), 0; (0,0), 1⟩`, and occupies **every** node: the row `1` by (E1)–(E4), and on the
row `0` the node `(0,0)` by the first robot and the nodes `(0,1) … (0,n−1)` by the second. By
the half turn, from `Up 0 0` the run stops in the tower `⟨(1,n−1), 0; (1,n−1), 1⟩` and occupies
every node.

**Theorem T (two rows).** For `m = 2` and `n ≥ 3`, from `S*` the run stops and every node is
occupied.
Proof. (S1) and (N4) give `Dn 1 1`. Claim: for `1 ≤ x ≤ n−2`, from `Dn 1 x` the run stops and
occupies every node. By induction on `n−2−x`: `x = n−2`: Lemma Last2. `x = n−3`: Lemma South to
`Up 0 0`, then Lemma Last2, half turn. `x ≤ n−4`: Lemma South to `Up 0 (n−3−x)`, Lemma North to
`Dn 1 (x+2)`, induction. ∎

**Two columns** (`n = 2`, `m ≥ 3`). Now `(0,1)` is the north-east corner.

**(K0) `S* → ⟨(0,1), 1; (1,1), 0⟩`**: robot on `(0,0)`: north-west corner, own 0, other 1 on the
cw neighbour: (1, cw = east). Robot on `(0,1)`: north-east corner (cw = south, ccw = west),
own 1, other 0 on the ccw neighbour: (0, cw = south).

The quarter turn `ρ : (r, c) ↦ (c, 1 − r)` maps the `2 × m` grid onto the `m × 2` grid, and the
rule commutes with it (Section 4.7). `ρ (Up 0 0) = ρ ⟨(0,0), 1; (0,1), 0⟩ = ⟨(0,1), 1; (1,1),
0⟩`: the state after (K0) is the quarter turn of the state `Up 0 0` of the `2 × m` grid.

**Theorem C (two columns).** For `n = 2` and `m ≥ 3`, from `S*` the run stops after `3m − 2`
rounds and every node is occupied.
Proof. (K0), then the quarter turn of Lemma Last2 (half turn) for the `2 × m` grid: the run from
`Up 0 0` there stops and occupies every node, so its image does. The final state is the tower
`⟨(m−1,0), 0; (m−1,0), 1⟩` in the south-west corner. ∎

(Read directly on the `m × 2` grid: after (K0) the robot on `(1,1)` walks south on the east wall
with colour `0`, the robot in the north-east corner follows it two nodes behind, the first
bounces in the south-east corner, they meet in a tower on `(m−2,1)`; the robot with colour `0`
steps west onto `(m−2,0)` and walks north on the west wall, bounces in the north-west corner and
comes back, while the other oscillates between `(m−1,1)` and `(m−1,0)`; they meet in the
south-west corner.)

### 4.7 Every admitted grid

**Frame independence.** In every view the action is defined from the walls and the other robot,
so turning the neighbourhood turns the move with it; at the two symmetric views (alone or in a
tower on an open node) the robot stays. Hence, under every admissible scheduler, the run of the
model is the run described above. For the same reason the rule commutes with the half turn `ψ`
of a grid and with the quarter turn `ρ` from the `A × B` grid onto the `B × A` grid: the run
from the image of a state is the image of the run, round by round, terminal states go to
terminal states and occupied nodes to their images. (Checked by machine for all views: Section
5.)

**Theorem (two robots, two colours, one start).** For every admitted grid —
`(2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)` — the rule of Section 4.1, started in
`S* = ⟨(0,0), 0; (0,1), 1⟩`, explores the grid and stops, for every admissible scheduler.

Proof. `n = 2` (so `m ≥ 3`): Theorem C. `m = 2` (so `n ≥ 3`): Theorem T. Otherwise `m ≥ 3` and
`n ≥ 3`: Theorem W. ∎

In the Lean model: the algorithm `⟨robots := 2, colours := 2, rule, start := fun _ _ => S*⟩`
satisfies `SolvesC alg m n` for every admitted `(m, n)`, and its `start` is a constant function.

## 5. Computer checks

Total computation for this report: about 35 CPU-seconds on one core (Python) and three runs of
`lake env lean` on the interface file (7 s each). No search was run. Files:
`search/grid-two-colour-fixed-start/` — `v3.py` (the table, the start, the run on all grids),
`tsim.py` (the simulator of the earlier report, copied), `check_phases.py`, `model_check.py`,
`allstarts.py`, `interface.lean`.

* `python v3.py 48` (5 s): from the fixed start the run explores and stops on **every grid with
  sides `2 … 48`** (2 × 2 excluded); the 26 views of the table are all used, and no view outside
  the table occurs.
* `python check_phases.py 16 40` (5 s): **every statement of Section 4** — (S1), (N1), the closed
  form of the walkers and the distance `≥ 3`, (N3), (N4), Lemma North and Lemma South with their
  coverage (for `2 ≤ m ≤ 16`, `3 ≤ n ≤ 16`), (E1)–(E5) (same range), (P1), (P2), (Q), (E6)–(E8),
  Lemma Last with its final state, its `2m + n − 3` rounds and its coverage, its half turn,
  Lemma Main with its coverage and its final state for every `x`, the cycle
  `Dn 1 x → Dn 1 (x+2)` in `2(m+n−2)` rounds (for `3 ≤ m ≤ 16`, `3 ≤ n ≤ 16`); (T6)–(T8), Lemma
  Last2 with its `3n − 3` rounds and its half turn, the claim of Theorem T for every `x` (two
  rows, `3 ≤ n ≤ 47`); (K0), the commutation with the quarter turn round by round, the final
  tower and the `3m − 2` rounds (two columns, `3 ≤ m ≤ 47`); and the theorem with the final
  state and the number of rounds of Section 4.5 on every grid with sides `2 … 40`. Output: "all
  checks passed: 80951 checks".
* `python model_check.py 24` (2 s): an **independent implementation of the Lean model's view**
  (own colour, content of the own node, least rotated copy of the neighbourhood; the rule
  computed on that canonical copy only; the move read through **every** rotation that realises
  it) agrees with the simulator at every round of every run on the grids with sides `2 … 24`
  (171 897 rounds; 484 robot-rounds have more than one admissible rotation — the robot alone on
  an open node in (E6) — and the robot stays in all of them).
* `lake env lean search/grid-two-colour-fixed-start/interface.lean` (7 s; from the root): no
  error. The file is the interface of the earlier report with the new table and the constant
  start (`def s0 (_m _n : ℕ) : St := SStar`); its glue is unchanged. In it:
  * `Rw_rot4` — the frame independence of the new rule, towers included — is **proved by the
    kernel** (`decide +kernel`); with it `runC_iter` (under every admissible scheduler the run
    of the model is the iteration of `nextS` from `SStar`) and `solvesC_of_halts` are proved;
  * `start_const : twoColFixed.start m n = toC SStar` is `rfl`, and
    `fixed_start_two_colours : ∃ alg : GridAlgo, alg.robots = 2 ∧ alg.colours = 2 ∧
    (∃ c, ∀ m n, alg.start m n = c) ∧ ∀ m n, admitted m n → SolvesC alg m n`
    is proved **from** the statements `halts_wide`, `halts_two`, `halts_cols`, which are `sorry`
    (Theorems W, T, C); the three row terms of the earlier report are proved from it as well;
  * the statements of Section 4 are there with signatures (`st_start`, `st_down`, `st_up`,
    `st_splitN`, `st_walkN`, `st_shiftN`, `st_leaveN`, `st_slide`, `st_e1 … st_e8`, `st_t6`,
    `st_t7`, `st_t8`, `st_k0`, `halts_last`, `halts_main`, `halts_last2`, …), as `sorry`;
  * five `#eval` print `true`: every one-round equation above with the **Lean** `nextS`, for
    `2 ≤ m ≤ 8`, `3 ≤ n ≤ 10` (walls and walkers), `3 ≤ m ≤ 8` (pair, slide, epilogue), two rows
    and two columns up to 14; and the **whole run from `SStar` with the Lean `nextS`** — it stops
    and every node is occupied — on every grid with sides `2 … 10` and on `13×14`, `14×13`,
    `17×3`, `3×18`, `19×2`, `2×19`.
  In the Lean file the two-column case is stated with the library's quarter turn
  `sig 2 m : (r, c) ↦ (m−1−c, r)`: `nextS m 2 SStar = swap (sigS 2 m (Dn 1 (m − 2)))`, that is,
  the state after (K0) is the image of the state `Dn 1 (m−2)` of the `2 × m` grid, to which
  Lemma Last2 applies directly (`ρ` of Section 4.6 is `sig` composed with the half turn).

* `python allstarts.py 14` (1 s): of the 36 configurations of two robots inside the block
  `(0,0), (0,1), (1,0), (1,1)` (24 on two nodes, 12 towers), `S*` is the only one from which the
  table explores and stops on every grid with sides `2 … 14`; and `S*` turned into each of the
  other three corners (corner robot `0`, robot `1` on the clockwise neighbour) works on every
  such grid.

What is machine-checked: the algorithm on all grids up to 48 × 48 (Python) and 10 × 10 (Lean
definitions), each lemma on small sizes, the frame independence for all views (kernel). What
rests on the paper proof alone: the extension of each lemma to all sizes; each is a one-round
reading of the table, the closed form of two walkers, or an induction on the column.

## 6. Caveats

* **Not proved in Lean.** The interface typechecks; the port would follow the plan of Section 5
  of the earlier report (the same template, `Theorems/GridPerpetualTwoColourTable*.lean`), with
  the statements of this report. It is not shorter than the port of the earlier table (the
  epilogue replaces the two preludes; the thin cases are simpler: no 3 × 3 exception, no
  separate class for three columns).
* **Towers.** In the start: none. In the runs: exactly one round with a tower on the grids with
  at least three rows and three columns (the tower `TW` of the epilogue, on a side node); on
  the grids with two rows or two columns that round and the terminal state, a tower in a corner
  (counted on all grids with sides up to 30; no run ever swaps two robots on an edge). The model
  and [Nagahama2022Grid] allow towers (§2.2 there: a node carries a multiset of colours; their
  Algorithm 11 even starts with one). In the *exclusive* model of [Bramas2023Chirality] this
  table is not an algorithm; a tower-free two-colour terminating algorithm was not looked for.
* **The start is in the north-west corner, in this orientation.** With common chirality a
  formation and its mirror image are different things; `S*` has the robot of colour `0` on the
  corner and the robot of colour `1` on its clockwise neighbour. By the rotation invariance of
  the rule, the same formation in any of the four corners works (corner robot `0`, clockwise
  neighbour `1`; checked, Section 5). With **this table**, `S*` is the only constant start
  inside the block `(0,0), (0,1), (1,0), (1,1)` that works on every grid with sides up to 14
  (all 36 configurations of the block were tried, towers included); in particular the mirror
  formation `⟨(0,0), 0; (1,0), 1⟩` does not work with it. Another table might accept it.
* **"Fixed" is the strongest reading used here** (the same constants on the grids with two rows
  and on the grids with two columns). The definition of [Nagahama2022Grid] is for `m ≥ 2`,
  `n ≥ 3` only; on that class the two-column case of Section 4.6 is not needed.
* **Common chirality is used** everywhere (clockwise against counterclockwise). Nothing here
  bears on the rows without chirality.
* **Running time** is `Θ(n (m + n))` rounds on the grids with at least three rows, `Θ(n²)` on two
  rows, `3m − 2` on two columns — not the `O(mn)` of a sweep.
* **Section 3, item 2** (why a prelude was not used) is a remark, not a result: no claim is made
  that a fixed start is impossible for the earlier table.
* The literature search for this report was short (two queries); it relies on the search of the
  earlier report, made the same day.

## 7. What remains open

* The Lean port (of this table rather than of the earlier one: it gives the stronger statement
  `fixed_start_two_colours`, and the row terms follow from it in the same way).
* A decision for the survey: the entry "three colours for two robots" of the variant
  `grid-fsync-stop-chirality` is false in both readings of the start; with this report there is
  no reading left (among: start per grid; one fixed corner formation) in which it holds, as long
  as towers are allowed. Whether it holds in an **exclusive** (tower-free) model is open.
* Whether **one** colour suffices for two robots in this model (open, as in the earlier report).
* An `O(mn)`-round algorithm with two robots and two colours.
* A table for the mirror start, and an algorithm whose set of starts is locally defined in the
  sense of §2.7 of [Bramas2023Chirality] (closed under translation: the pair anywhere in the
  grid). The second is a different question: this report keeps the corner.

## Lean port (10 November 2026)

**Status: done.** The theorem of Section 4.7 is proved in Lean for **every admitted grid**, from
the one constant start `S*`, with two robots and two colours, and the two generated rows of
`model_grid_fsync_stop_chirality` are refuted with exactly the generated propositions under `¬`.
No `sorry`, `admit`, new `axiom` or `native_decide`; the only `decide +kernel` is the frame
independence of the table (`Rw_rot4`, all `2 · 3 · 5⁴ · 4` cases, part of a 7-second file). This
supersedes "Not proved in Lean" in Sections 0, 5, 6 and 7 above.

### Files and names

All new, in `MobilityMatters/Survey/ExplorationLuminous/`, namespace
`MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed` (the rows in
`…GridTwoColourFixedRows`). The table, the rule, the start, the algorithm and the glue are those
of `search/grid-two-colour-fixed-start/interface.lean`, word for word.

| file | content |
|---|---|
| `GridTwoColourFixed.lean` (618 lines) | `tab` (26 entries), `act`, `twc`, `Rw`; `Rw_rot4` (kernel), `Rw_rot`, `Rw_rot1`; `mvR`, `nextS`, `SStar`, `s0` (constant), `twoColFixed`; glue `world_move`, `wstep_toC`, `stepC_world`, `runC_iter`, `Halts`, `solvesC_of_halts`, `start_const`; symmetries `nextS_sigma`, `nextS_psi`, `nextS_swap`, `iter_sigma`, `iter_swap`; tours `Tour`, `tour_trans`, `tour_walk`, `tour_walk'`, `tour_step`, `tour_sigma`, `tour_psi`; halting runs `halts_of_tour`, `halts_of_fixed`, `halts_swap`, `halts_sigma`, `halts_psi`; one round `mvR_adj`, `mvR_far`, `mvR_tow` (a robot in a tower), `nextS_mk` |
| `GridTwoColourFixedSteps.lean` (349) | the one-round statements: (S1) `st_start`, (K0) `st_k0`, (P1) `st_down`, (P2) `st_up`, (N1) `st_splitN`, (N2) `lone_N`, `st_lone2N`, `pN`, `qN`, `wN`, `pN_next`, `qN_next`, `pN_qN_far`, `st_walkN`, `wN_one`, `wN_end`, (N3) `st_shiftN`, (N4) `st_leaveN`, (Q) `st_slide`, (E1) `st_e1`, (E2) `st_e2`, `st_e2'` (`n = 3`), (E3) `st_e3`, (E4) `st_e4`, (E5) `st_e5`, (E6) `st_e6`, (E7) `st_e7`, (E8) `st_e8`, the two corner walkers of two rows `lone_SW`, `lone_NW`, (T8) `st_t8` |
| `GridTwoColourFixedWide.lean` (291) | Lemma North `tour_north`, Lemma South `tour_south` (by the half turn), `tour_down` (P1 and Q), `tour_up` (P2), `tour_epi` (E1–E4), `tour_west` (E5–E7), Lemma Last `halts_last`, its half turn `halts_last_psi`, Lemma Main `halts_main`, **Theorem W** `halts_wide` |
| `GridTwoColourFixedThin.lean` (217) | (T6) `st_t6` (`xK`, `yK`, `KK`), (T7) `st_t7`, `tour_KK`, Lemma Last2 `halts_last2`, its half turn `halts_last2_psi`, the claim of Theorem T `halts_two_main`, **Theorem T** `halts_two`, **Theorem C** `halts_cols` |
| `GridTwoColourFixedSolves.lean` (61) | `s0_on`, `s0_halts`, **the solver** `twoColFixed_solves : ∀ m n, (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2) → SolvesC twoColFixed m n`, and `fixed_start_two_colours : ∃ alg : GridAlgo, alg.robots = 2 ∧ alg.colours = 2 ∧ (∃ c, ∀ m n, alg.start m n = c) ∧ ∀ m n, admitted m n → SolvesC alg m n` |
| `GridTwoColourFixedRows.lean` (75) | `two_colours_stop_chirality : Claim model_grid_fsync_stop_chirality (Bound.exact 2) (Bound.atMost 2) finite finite`; **`not_lb_colours_stop_chirality : ¬ Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1 model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions`**; **`not_optimal_colours_stop_chirality : ¬ Claims.exploration_luminous.obligation_optimal_colours_grid_fsync_stop_chirality …`** (its second conjunct is the first row); `twoColFixed_start_const` (the witness's start is `toC SStar` on every grid, `rfl`) |

Status of each piece: all **proved**. The two rows: the first is `QuestionOn M (fun _ => True)
(Bound.exact 2) (Bound.atMost 2) finite finite`, i.e. `¬ ∃ alg, …`, and its negation follows from
the solver directly (witness `twoColFixed`, admitted instance the `2 × 3` grid); the second is
`Claim … (Bound.atMost 3) … ∧ QuestionOn …` and its negation follows from the negation of its
second conjunct. Nothing weaker than the row had to be stated. The goal is not vacuous: the
model has an admissible scheduler for every algorithm
(`Assemble.LuminousGridVariants.canonSchedC_admissible`).

### Deviations and repairs (the paper proof refereed by Lean)

* **No statement of Section 4 failed.** Every one-round statement, every lemma and the three
  theorems were proved as stated; no repair of the table, of the start, of a round or of a
  coverage claim was needed, and the simulators were not needed to diagnose anything.
* **Forms.** The one-round statements are written with successor forms where the report writes
  `r − 1`, `x − 1` (e.g. (P2) as `Up (r+1) x → Up r x` for `r + 2 < m`; (N1) as `Up 0 (x+1) →
  ⟨(0,x),1;(0,x+3),0⟩`; (E1) as `Dn R (c+1) → ⟨(R,c),0;(R,c+2),1⟩` with `R + 1 = m`), with the
  same conditions; the lemmas are then used at the report's names through `next_eq`. (P1) and
  (Q) are merged in `st_down'`.
* **Hypotheses weaker than the report's**: (E8) `Rt 0` is terminal for `m ≥ 2` (report: `m ≥ 3`);
  (T8) the corner tower is terminal for `m, n ≥ 2`.
* **Coverage of Lemma Main** is stated as `VMain m n x v := v.1 < m ∧ v.2 < n ∧ ((1 ≤ v.1 ∧ x ≤
  v.2) ∨ v.1 + 1 = m ∨ v.2 = 0 ∨ (x + 3 ≤ n ∧ v.1 = 0))`: the report's items 1–4, with the
  column `n − 1` folded into item 1 and the column `0` in **all** rows (the report says rows
  `1 … m−1`; the node `(0, 0)` is occupied as well in each of the three cases of the induction,
  which Lean checked).
* **Round counts are not formalised**: `Tour` and `Halts` carry an existential number of rounds,
  so the counts `n`, `2m + n − 3`, `2(m + n − 2)`, `3n − 3`, `3m − 2` of Section 4 are not checked
  by Lean (they are not needed for `SolvesC`).
* **Two columns** are read as in the interface: (K0) gives `⟨(0,1),1;(1,1),0⟩ =
  swap (sigS 2 m (Dn 1 (m − 2)))`, the image under the library's quarter turn
  `sig 2 m : (r, c) ↦ (m−1−c, r)` of the state `Dn 1 (m−2)` of the `2 × m` grid, to which Lemma
  Last2 applies directly (the report's `ρ` is `sig` composed with the half turn).
* The intermediate signatures of the interface file are not all kept literally (successor
  forms); the interface file itself is unchanged (it is a design file outside the library and
  keeps its `sorry`s). The final statements `twoColFixed_solves`, `fixed_start_two_colours`,
  `two_colours_stop_chirality`, `not_lb_colours_stop_chirality`,
  `not_optimal_colours_stop_chirality` are exactly those of the interface.
* Tactic macros of the new files have new names (`xadj`, `yfar`, `xtow`, …, `fxsteq`, `fxcov`),
  so that they do not clash with the macros of `GridPerpetualTwoColourTableWalk.lean` (which are
  reused: `exs`, `trule`, `farr`) or with identifiers elsewhere.

### Build commands (targeted, `LEAN_NUM_THREADS=3`, from the repository root)

```
lake build MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed        # exit 0
lake build MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedSteps   # exit 0
lake build MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedWide    # exit 0
lake build MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedThin    # exit 0
lake build MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedSolves  # exit 0
lake build MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedRows    # exit 0
```

"Build completed successfully"; warnings only (deprecated `if_pos`/`if_neg`/`if_true`, as in the
templates). Elaboration times (`lake env lean`, one file each): 7.1 s, 4.3 s, 5.4 s, 4.3 s; the
other two about 3 s. No bare `lake build` was run; the new modules are **not** added to
`MobilityMatters.lean` or to any tracker (left to the main session).

### Axiom audit

`#print axioms` (in `GridTwoColourFixedSolves.lean`, `GridTwoColourFixedRows.lean`, and a scratch
file importing the rows): `Rw_rot4`, `halts_wide`, `halts_two`, `halts_cols`,
`twoColFixed_solves`, `fixed_start_two_colours`, `two_colours_stop_chirality`,
`not_lb_colours_stop_chirality`, `not_optimal_colours_stop_chirality` each depend on
`[propext, Classical.choice, Quot.sound]` only. `grep -w 'sorry\|admit\|axiom\|native_decide'`
on the six files: no match.

### What this changes

With the port, the refutation of "three colours for two robots" in the terminating chirality
row is machine-checked in the strongest reading of Section 1 (one constant start for every
admitted grid, the grids with two rows and with two columns included). The rows
`lb_Bramas2023Chirality_grid_fsync_stop_chirality_1` and
`optimal_colours_grid_fsync_stop_chirality` can be marked **NEGATION PROVED** by the main
session. Still open, as in Section 7: an exclusive (tower-free) two-colour algorithm, one colour
for two robots, an `O(mn)`-round algorithm.
