# Three robots, three colours, every grid (4 Nov 2026)

Terminating grid exploration, FSYNC, phi = 1, no chirality, towers allowed, designated start
per grid.  `alg32` (three robots, two colours; `search/grid2/alg32.py`) explores every grid with
`m >= 4` rows and `n >= 3` columns (proved in Lean for every such grid:
`Theorems/GridThreeRobotsTwoColoursAll.lean`), but fails **from every start** on the grids of
width two and on `3 x 3` (exhaustive search).

* `extend_strips.py`: keeps the 37 views `alg32` uses on the large grids and finds, by lazy SAT, 8
  new views and a start (a W-K tower at the corner, a W next to it) that explore every `m x 2`
  strip (checked for `3 <= m <= 30`).  No extension with two colours exists for `3 x 3` (every
  start exhausted).
* `extend_three_colours.py`: with a **third colour**, a start using it reaches only new views, so
  the large-grid and strip views stay as they are; it finds a `3 x 3` extension.  The combined
  table (128 views) is `table_three_robots_three_colours.json`.
* `verify_all.py`: one table, the start chosen per grid (the large start, the strip start, the
  `3 x 3` start, transposed when the grid is transposed), explores and terminates on **every grid
  from `2 x 3` to `20 x 20`**, both orientations.

So three robots with three colours suffice on the survey's whole range (`a >= 2, b >= 3`) for
`grid-fsync-stop`, one robot fewer than [Nagahama2022Grid]'s four robots and three colours;
computationally beyond the large grids (the strips: up to 30; `3 x 3`: one grid).  **Proved in Lean (4 Nov 2026)** for the two-colour part: the extended table (the 37 views + the 8
strip views) explores and terminates on every grid with `m >= 4`, `n >= 3` (its runs there are the old
runs) and on every `m x 2` strip, `m >= 3` (a four-round cycle moving the group one row south), for
every scheduler (`Theorems/GridThreeRobotsStrips.lean`).  Only `3 x 3`, which needs the third colour,
is not proved in Lean.
Each run takes a few seconds to a few minutes on one core.

**All proved in Lean (4 Nov 2026)**: `Theorems/GridThreeRobotsThreeColours.lean`,
`explores_terminates_every_grid`: one three-robot, three-colour table, start per grid, explores and
terminates on every grid with `m >= 2, n >= 3` or `m >= 3, n = 2`, for every scheduler.  The `3 x 3`
extension used there is not the one in `table_three_robots_three_colours.json`: that one changes a view
without the third colour (`W, w1; empty, w1, empty, wall`), so it was re-searched with every view
without the third colour frozen; the start W(0,0), K(0,1), R(1,0) and four views showing the third
colour suffice.  The two-colour runs embed (colour `2` never appears in them), and the grids with three
or two rows are the transposes of covered ones (the canonical view is invariant under transposition).

**Two colours on `3 x 3` (open).**  `three_by_three_two_colours.py` keeps the 40 views the large
grids and the strips use (the 37 and the 3 strip views actually reached) and searches a two-colour
`3 x 3` extension from every start (1320 starts of three robots).  With 1500 SAT iterations per start:
642 starts UNSAT, 218 UNSAT because the run only meets frozen views, 460 inconclusive; a second pass
with 12000 iterations on the inconclusive ones, stopped at the 10-minute budget, left 415 inconclusive.
No extension was found.  A full answer needs a larger experiment (all inconclusive starts to
completion, perhaps a few CPU-hours), not run.  With a third colour the extension exists (above).

**Full run (4 Nov 2026, `three_by_three_full.py`, log `three_by_three_full.log`).**  One start per
symmetry class of the square: 192 classes.  The first class is UNSAT at once; the lazy SAT search on
the second class ran for the whole 2-hour limit of the run without an answer, and the run was stopped
there.  So the counterexample-guided search does not settle every start in reasonable time; a
complete answer needs a different method (an eager encoding of the 3 x 3 run, or a bound on the
number of rounds on 3 x 3 so that the SAT instance is finite), not more time with this one.

**Exact depth-first search (4 Nov 2026, `three_by_three_dfs.py`, `three_by_three_dfs2.py`, logs).**
The run on `3 x 3` is deterministic once the table is fixed, so the search follows the run and branches
only on the action of a view it meets for the first time (the 40 views frozen); a branch ends in a
loop, a stop with an unvisited node (backtrack) or success.  Of the 192 symmetry classes of starts,
**130 have no two-colour extension** (search complete); **62 are unsettled** (no answer within 30 s
each, about 31 minutes for the 62; unsettled starts in `unsettled_62.txt`).  No extension was found.
The approved budget for this question (1-3 CPU-hours) is used up; settling the 62 needs either much
more time or a smarter pruning (e.g. symmetry of the run, or a bound on the number of rounds).

A bounded variant (`three_by_three_dfs_bounded.py`, runs of at most 40 rounds, 8 s per start) also
leaves all 62 unsettled: the tree is wide (many first-time views, each with up to ten actions), not
only deep.  A further attempt needs a different idea (symmetry breaking inside the run, or an eager
SAT encoding of a bounded run), and more than the small-computation budget.

**Found: two colours on `3 x 3` (4 Nov 2026, `three_by_three_eager.py`).**  An eager SAT encoding (all
1140 configurations of three robots with two colours on `3 x 3`, the successor of each under every
combination of actions of its views from `model.step`, the run unrolled for 30 rounds, exactly one
configuration per round, every node visited, terminal at the end) settles the first unsettled start
class in about 3 minutes: **SAT**.  The start two W robots at (0,0) and a W at (0,1), with 18 new
views (`two_colour_3x3.json`), explores `3 x 3` and terminates; the 40 frozen views are untouched, so
the large grids and the strips are unchanged.  `verify_two_colours.py`: the 58-view two-colour table,
start per grid, explores and terminates on every grid from `2 x 3` to `20 x 20`, both orientations.
So **three robots with two colours** suffice on the survey's whole range (computationally on `3 x 3`).

