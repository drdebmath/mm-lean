# Theorem 3 of [Bramas2023Chirality], thin grids: one two-colour table for every grid with sides 2..24

Model: `assemblePerpChirality` (two robots, two colours, FSYNC, phi = 1, common chirality, towers
allowed, a designated start for each grid), simulated as in `marker_walker.py`. The views and
action codes are those of `theorem3_search.c` and `theorem3_search_report.md`.

## Result: FOUND

**An exclusive table.** It has 25 views and two colours. It explores **every m × n grid with
2 ≤ m, n ≤ 24** perpetually, from a designated start that depends only on the short side. That
is 529 grids, both orientations included. Along each run:
* no tower forms and no two robots swap along an edge, so the table is in the paper's
  exclusive model;
* the scheduler never has a choice, because R1 holds: a robot stays at a symmetric view;
* no view outside the table is met.

So in the generated model, no grid with a side ≤ 24 witnesses the obligation
`lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1`. For the grids with sides ≤ 24 the
obligation is **false**. This is checked, not proved, for the grids with a larger side.

**How it relates to the 13-view broad-run table.**
* **Twelve views are kept.** One view used on the large grids is changed: *side, own colour 1,
  a 0 below*. The old action was "right, become 0"; the new one is **"stay, become 0"**.
* **Twelve views are added.**
* **The large grids still work.** They are still explored from the old start (colour 1 on (0,0),
  colour 0 on (0,3)). The period on N × N is now 8N² − 24N + 36, for example 596 on
  10 × 10 and 4068 on 24 × 24; this matches every N from 6 to 24. The pre-period is 0.

### The exclusive table (`theorem3_thin_verify.py`, `NEW_EXCL`)
Frames are as in `marker_walker.py`.
- On a side, the wall is up and right is clockwise.
- At a corner, the two moves are cw (along the next side) and ccw.
- In the open, p is the direction of the other robot.
- Actions are written (colour, move).

| view | action | note |
|---|---|---|
| open, free, own 0 | stay, become 1 | new; symmetric view, so the robot stays (R1) |
| open, 0 sees 1 at p | p+1, keep 0 | broad run |
| open, 1 sees 0 at p | p+3, keep 1 | broad run |
| open, 0 sees 0 at p | p+1, become 1 | |
| open, 1 sees 1 at p | p+1, keep 1 | new (slide) |
| side, alone, 0 / 1 | right, keep 0 / left, keep 1 | |
| corner, alone, 0 / 1 | ccw, become 1 / cw, become 0 | bounce |
| side, 0 sees 0 below | down, keep 0 | |
| side, 0 sees 1 below | left, keep 0 | new |
| side, 1 sees 0 below | **stay, become 0** | **changed** (was right, become 0) |
| side, 1 sees 1 below | right, keep 1 | new (slide) |
| side, 0 sees 0 on the left | stay, become 1 | new |
| side, 0 sees 1 on the left | right, keep 0 | |
| side, 1 sees 0 on the left | down, become 0 | |
| side, 1 sees 1 on the left | down, keep 1 | new (slide) |
| side, 0 sees 1 on the right | right, keep 0 | |
| side, 1 sees 0 on the right | left, keep 1 | |
| corner, 0 sees 0 cw | stay, keep 0 | new |
| corner, 0 sees 1 cw | cw, keep 0 | new |
| corner, 1 sees 1 cw | cw, keep 1 | new (slide) |
| corner, 0 sees 0 / 1 ccw | cw, keep 0 | new |
| corner, 1 sees 0 ccw | cw, become 0 | new |
| anything else | stay, keep colour | never met from the designated starts |

**Designated starts.** They are given for m ≤ n. For m > n, rotate the start by a quarter turn,
which keeps the chirality.
* **Short side 2:** colour 0 on (0,0) and colour 0 on (1,0). On 2 × 2, colour 0 on (0,0) and
  colour 0 on (0,1).
* **Short side 3:** colour 0 on (0,0) and colour 0 on (1,1).
* **Short side ≥ 4:** colour 1 on (0,0) and colour 0 on (0,3). This is the start of the
  broad-run table.

**A second table, with towers.** It has 31 views and the same single change. It explores the
same 529 grids, but it forms towers on sides and corners. Towers are allowed in
`assemblePerpChirality`, but not in the paper. It is `NEW` in `theorem3_thin_verify.py`, and
its log is `theorem3_thin_verify.log`. The exclusive table is the stronger result, so it is the
one reported.

## What was searched (`theorem3_thin.c`)

**No new kinds of view.** In a grid with both sides ≥ 2, no node has two opposite walls. So the
42 views of `theorem3_search.c` are **all** the views of every admitted grid. Thin grids meet
the same views as large grids, only in other combinations. A completion is therefore *not*
independent of the large-grid table.

**R1 is kept.** It was never relaxed: the tables found satisfy it. So the scheduler's choice
never arises.

**The lazy DFS.**
* **Grids.** Grids are taken in a fixed order. For each grid, the search tries every start
  with one robot on the corner (0,0). This is complete, because an exploring cycle visits
  (0,0) and is reached from each of its own configurations.
* **Simulation.** The search simulates the run, and branches over the actions of a view as soon
  as a view with no action is met.
* **Success on a grid.** When the lasso closes and its cycle covers the grid, the search moves
  on to the next grid with the extended table. Otherwise it backtracks.
* **Large grids.** For grids with both sides ≥ 6, the starts are the old start, then the broad
  run through a central node, heading E or N. This is the start set of the earlier report.
* **Options.** `FIXED` keeps the 13 old views; `UNFIX` frees chosen ones; `SLIDE` preloads the
  hand-made (1,1) gadget below; `EXCL` makes a tower or an edge swap kill the branch; `MAXV`
  caps the number of new views.

Runs and logs (about 8.5 CPU-minutes in all, one core):

| run | space | result |
|---|---|---|
| all 13 old views fixed, short side 2..5, n ≤ 24 | full | stuck on 5 × 6 (time limit 30 s) |
| ONLY = 4 (13 fixed) | 4 × 4 .. 4 × 24 | found at once |
| ONLY = 3 (13 fixed) | 3 × n | stuck on 3 × 7 (15 s); found at once with `SLIDE` |
| GRID = 5 × 6 (13 fixed), MAXV = 1..9 | every completion with ≤ 9 new views met on the lasso | **exhausted, none** (MAXV = 9: 1.0e8 DFS nodes, 13 s) |
| GRID = 5 × 6, only the broad run fixed | full | found at once |
| `SLIDE`, 13 fixed, short side 2..4 (`theorem3_thin_2to4.log`) | 66 grids | **found** (towers allowed); also with `EXCL` (`theorem3_thin_excl_2to4.log`) |
| `SLIDE`, one old view freed at a time, 18 test grids incl. 5 × 6, 10 × 10, 11 × 11 (`theorem3_thin_unfix1.log`, 7 s each) | 11 runs | found when entry 6 or 7 is freed; time limit otherwise |
| the same with `EXCL` (`theorem3_thin_excl_unfix1.log`, 4 s each) | 11 runs | found when entry 6, 8 or 9 is freed; exhausted for entries 0, 3, 4, 5, 11, 12 (on this grid list) |
| entry 6 freed, 163 grids (`theorem3_thin_gridlist.txt`; logs `theorem3_thin_unfix6.log`, `theorem3_thin_excl_unfix6.log`) | short side 2..5 × n ≤ 24, plus squares and rectangles 6..16 | **found**, with and without `EXCL` |

(Entry numbering follows the array `T` in `theorem3_thin.c`. Entry 6 is (side, 1 sees 0 below),
entry 7 is (side, 0 sees 1 on the left), entry 8 is (side, 1 sees 0 on the left), and entry 9 is
(side, 0 sees 1 on the right).)

### Findings along the way
* **3 × n and 4 × n.** The fixed 13 views are compatible with these. The gadget "(1,1) pair
  slides clockwise round the boundary" adds four new views:
  - open, 1 sees 1: p+1;
  - side, 1 sees 1 below: right;
  - side, 1 sees 1 on the left: down;
  - corner, 1 sees 1 cw: cw.

  The pair runs round the outer two rings, and on these grids the outer two rings are the whole
  grid.
* **5 × even.** With the 13 views fixed, no completion that meets at most 9 new views explores
  5 × 6. The search with more new views did not finish. Two reasons explain this.
  - **The interior is reached only by fixed moves.** Under R1, the interior row of 5 × n
    (row 2, columns 2..n−3) can be reached only by moves of an adjacent pair in the open.
  - **Same-colour pairs in the open are useless.** By the half-turn symmetry, a (1,1) pair in
    the open either stays, swaps, or splits into free robots, and a free robot is frozen for
    ever unless the other robot passes next to it. A case check shows this never happens in
    5 × n. So the interior is reached only by the fixed broad run and the fixed (0,0) move.

  That is why one *used* view has to change. Changing entry 6 to "stay, become 0" turns the old
  arrival rule into a one-round pause, and the large grids are still explored.

## Independent checks
These use `theorem3_thin_verify.py`. It runs the canonical-view simulator of `marker_walker.py`
through the relational rule of `theorem3_verify.py`. The table there is typed in by hand from
the C log, and the scheduler's choices at symmetric views are reported.
* **The exclusive table.** Run as `python3 theorem3_thin_verify.py 2 24 -excl`, log
  `theorem3_thin_verify_excl.log`, 6.4 s. On every m × n with 2 ≤ m, n ≤ 24 (529 grids), the run
  from the designated start is checked:
  - it reaches a cycle that covers every node;
  - it makes 0 scheduler choices;
  - it meets 0 undefined views;
  - it forms no tower and makes no edge swap.
  - The pre-period is 0 for short side ≥ 4, and 1 for short sides 2 and 3.
* **The towers table.** Run as `python3 theorem3_thin_verify.py 2 24`, log
  `theorem3_thin_verify.log`, 4.8 s. All 529 grids are explored, with no choices and no
  undefined views, but with towers.

## Consequences and caveats
* **No witness among small grids.** No grid with sides in 2..24 witnesses the obligation. If
  Theorem 3, or the Lean obligation, is true, it must be true because of grids with a side > 24.
  No evidence points that way: the periods grow smoothly.
* **The paper's model.**
  - The table is exclusive, deterministic, and stays at symmetric views, so it is
    well-defined for self-inconsistent robots.
  - **Not checked:** whether the paper allows a start chosen by the algorithm per grid. Ours
    depends only on whether the short side is 2, 3 or ≥ 4. If the paper fixes the start, or
    lets the adversary choose it, this is not a counterexample there.
* **Not proved for all grids.** Correctness on all grids is checked up to 24, not proved. A
  proof for every m, n, or a Lean certificate on a finite class, is the next step. The period
  formula on N × N, 8N² − 24N + 36, is fitted from 6 ≤ N ≤ 24, not proved.
* **Search bounds.** The negative results are bounded. "No completion of the 13 fixed views on
  5 × 6" is exhaustive only up to 9 new views. "Exhausted" for one freed view refers to the
  18-grid test list.
* **The simulator is shared.** Both the C search and the Python check use the same encoding of
  views. The Python side evaluates the rule on the canonical copy chosen by `marker_walker.py`,
  so rotation equivariance is automatic. The decoding of the relational codes, though, is a
  shared convention of `theorem3_verify.py` and `theorem3_search.c`. It was checked earlier
  against the marker/walker table.
