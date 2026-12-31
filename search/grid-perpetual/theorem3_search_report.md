# Theorem 3 of [Bramas2023Chirality]: a bounded search for one table that works on 10 x 10 and 11 x 11

Model: `assemblePerpChirality` (FSYNC, phi = 1, common chirality, two robots, two colours,
towers allowed, a designated start for each grid), simulated as in `marker_walker.py`.

## What was searched (`theorem3_search.c`)
* **Views.** There are 42 views, written relative to the walls and to the other robot. Each is
  a view on the canonical views: a view with a wall or a visible robot has exactly one rotation
  that realises it.
* **R1.** At the two views that are symmetric under rotation (a free robot, and a tower in the
  open) the move is `stay`. So the scheduler never has a choice, and the run from a start is
  deterministic.
* **The open pair** (`theorem3_open.py`). Under R1, only an adjacent pair of different colours
  travels through the interior. Its orbit drifts in only four ways, all straight runs. Up to a
  colour swap they are the *column run* (0 follows, 1 leads) and the *broad run* (the robots
  side by side, moving perpendicular to the line that joins them).
* **Starts.** Every exploring cycle contains the run through a central node. So, after a rotation
  of the grid, a few canonical starts suffice. Under R1 this is complete.
* **The search.** A lazy DFS over the actions of the views that are actually met. Both grids are
  simulated in lock-step with the same partial table. A branch dies as soon as either grid closes
  a lasso that does not cover it.
* **Restrictions.**
  - `EXCL`: no tower and no edge swap. This is the paper's exclusive model.
  - `MAXV`: at most K views assigned beyond the fixed run.
  - `SKEL`: keep part of the marker/walker table fixed.
* **Size of the full exclusive tree** (Knuth estimates): about 1e12 nodes for 11 x 11 with
  10 x 10. That is out of budget, so the space was bounded by `MAXV`.

## Runs (logs `theorem3_search_*.log`; about 4 CPU-minutes in all, on one core)
| run | space | result |
|---|---|---|
| calib | 10x10 alone and 11x11 alone, SKEL = 15 or 8, MAXV = 12 | found, both parities separately (about 1 s and 10 s) |
| A | 11 & 10, column run, SKEL = 15, MAXV = 12 | time limit (60 s), none found |
| B | 11 & 10, column run, SKEL = 8, MAXV = 12 | **exhausted, none** (35M nodes, 24 s) |
| C | 11 & 10, column run, full space, MAXV = 11 | **exhausted, none** (141M nodes, 42 s) |
| D | 11 & 10, broad run, full space, MAXV = 11 | **FOUND** (20M nodes, 8 s) |

## The table found (run D)
Frames are as in `marker_walker.py`.
- On a side, the wall is up and right is clockwise.
- At a corner, the two moves are cw (along the next side) and ccw.
- In the open, p is the direction of the other robot.

| view | action |
|---|---|
| open, own c sees the other colour at p | step to p+1 if c = 0, to p+3 if c = 1; keep colour (the broad run) |
| open, 0 sees 0 at p | step to p+1, become 1 |
| side, alone | colour 0: right (cw), keep 0; colour 1: left (ccw), keep 1 |
| corner, alone | colour 0: ccw, become 1; colour 1: cw, become 0 (bounce back) |
| side, 0 sees 0 below | down, keep 0 |
| side, 1 sees 0 below | right, become 0 |
| side, 0 sees 1 on the left / right | right, keep 0 |
| side, 1 sees 0 on the left | down, become 0 |
| side, 1 sees 0 on the right | left, keep 1 |
| anything else | stay, keep colour (never met on the exploring cycle) |

**Start:** colour 1 on the NW corner (0,0), colour 0 on (0,3).

**Mechanism.**
1. The broad run hits a wall.
2. The two robots split and walk in opposite directions to the two corners of that side.
3. Each bounces at its corner.
4. They meet again at the *mirror* position.
5. They leave as a broad run shifted by one line.

So the bounce on the wall is an integer reflection, not a parity bit. This is the mechanism
that the parity analysis of the plan (marker + walker) does not cover.

## Independent checks
These use the simulator of `marker_walker.py`: the canonical-view model, with scheduler
choices reported.
- **All starts** (`theorem3_verify.py`): every configuration is tried as a start, through the
  functional graph of the step.
  - Every square 5..15 is explored.
  - Every m x n with 6 <= m, n <= 12 is explored.
  - Not explored: every 3 x n; 4 x 4 and 4 x odd; 5 x even (log `theorem3_verify_*.log`).
- **One start** (`theorem3_verify_large.py`): from the start above, every m x n with
  6 <= m, n <= 24 (361 grids) is explored.
  - The pre-period is 0.
  - The scheduler never has a choice, no tower forms, and no two robots swap.
  - The period on N x N is 8((N-3)^2 + (N-3) - 1).

## Consequences and caveats
* **The proof of Theorem 3.** It takes a grid of size at least 10 x 10 with an even side.
  This table explores every such grid that was checked (sides up to 24). So the proof's
  large-grid argument is wrong, not only incomplete. The table is exclusive and never moves
  at a symmetric view, so it is also an algorithm in the paper's own model (well-defined,
  self-inconsistent robots).
* **The statement of Theorem 3 may still hold.** The paper's definition (§2, l. 275) asks for
  **every** grid with at least n lines and n columns, where n = 2 is the number of robots. The
  Lean obligation also asks for every side >= 2. This table fails on 3 x n, 4 x odd and
  5 x even. The theorem can therefore now be true only because of thin grids.
* **Not proved.**
  - Correctness on all grids with sides >= 6 is checked up to 24, not proved.
  - R1, the restriction to `MAXV`, and the fixed run were used only to *find* the table. They
    are not needed for its correctness.
* **Next experiments** (not run):
  - Search for a completion of the 29 unused views, or another table, that also handles the
    grids with sides 2..5. Starts there must be arbitrary.
  - Give a Lean certificate on the class {10 x 10, 11 x 11}, or a proof for every m, n >= 6.
