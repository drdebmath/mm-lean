# Theorem 3 of [Bramas2023Chirality] (two robots, two colours, φ = 1, chirality): status and plan

**Target.** `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1` over the generated model
`assemblePerpChirality` (`Assemble/LuminousGridPerpetual.lean`):

```
QuestionOn M (fun _ => True) (Bound.exact 2) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite
```

This says that no algorithm of exactly two robots with at most two colours meets the goal
(perpetual exploration, every admissible rotation scheduler) on every grid it admits (sides ≥ 2).
The target also has a second use: it is the second conjunct of
`optimal_colours_grid_fsync_perpetual_chirality`.

**Status (5 Nov 2026): not proved. The published proof has a gap, and the statement is open.**
What is proved here instead is a Lean certificate that the gap is real: two robots with two
colours **do** perpetually explore the 11 × 11 grid in the generated model. Any proof of the
obligation must therefore choose its grid's parity, and must handle the gadget described below.

## 1. The model

`assemblePerpChirality` works as follows.
- **Robots and rules.** There are two robots, each with a light of `k ≤ 2` colours. The rule
  table is defined on the canonical views: the least of the four **rotated** copies of
  (own colour, own node's colour counts, four neighbours). A neighbour is a wall or a vector of
  colour counts.
- **Scheduler.** FSYNC. In each round the scheduler gives each robot a rotation that realises
  its canonical view.
- **Towers.** Towers are allowed.
- **Start.** The start is designated per grid.
- **Goal.** Every node is occupied infinitely often, under every admissible scheduler.

With φ = 1, a robot sees only its four neighbours, so diagonal nodes are invisible. Two facts
about the scheduler follow, both for grids with sides ≥ 3:
- **When the scheduler has a choice.** A view is rotation-symmetric only when the robot sees no
  wall and no robot on a neighbour. That covers a *free* robot, and the members of a tower in
  the open.
- **Robots that see a wall or another robot.** Their move is determined by the rule.

## 2. Literature

| Paper | Model | Result | Bearing |
|---|---|---|---|
| Bramas, Lafourcade, Devismes, TCS 977 (2023), ICDCN 2021 | FSYNC, φ = 1, common chirality, exclusive, opaque, self-inconsistent | Thm 3: two robots, two colours cannot perform perpetual exploration (PFGE). Thm 5: V^one_32 (2 robots, 3 colours) works. | The claim we want. The proof (pp. 19–21 of the TCS version) takes a grid ≥ 10 × 10 with an **even** number of lines or columns. After a crossing, it assumes the pair either stays in a bounded box, or leaves the wall straight back, or follows the wall to a corner. It never treats a *split* in which one robot leaves the other behind. |
| Rauch et al., NETYS 2021 | no chirality, exclusive | 2 robots fail, any number of colours | Different symmetry group (reflections help the adversary). Does not transfer: with chirality, 3 colours suffice. |
| `proof/grid-two-robots.md` (ours) | no chirality, towers, terminating | 2 robots fail | Its adversary uses **mirror choices** (reflections), which do not exist with chirality. |
| Bramas et al., SSS 2024 / TCS 2026 (async grid) | ASYNC | φ = 1 impossible for any team | Different scheduler. |

A web search (extended mode, Nov 2026) found no erratum and no later paper revisiting
Theorem 3. Not accessed: the full text of the TCS 2026 async paper, and Google Scholar's
citing papers.

**Verdict.**
- **The gap.** The published proof has a gap (confidence high: the Lean certificate below is
  a concrete run, on a grid ≥ 10 × 10, of exactly the kind the case analysis excludes).
- **The theorem.** Whether the theorem is true is open: the paper's grid (an even side) does
  defeat our gadget.

## 3. The gap: a marker and a walker

The algorithm is `search/grid-perpetual/marker_walker.py`, and in Lean `mwAlgo`. It has two
colours `0` and `1`. Frames: on a side, the wall is "up" and "right" is clockwise along the
side; in the open, directions are taken relative to the other robot at `p`.

| view | action |
|---|---|
| free (no wall, no robot) | stay, flip colour (the **marker**) |
| open, 0 sees 1 at `p` | step to `p` (follow) |
| open, 1 sees 0 at `p` | step to `p+2` (lead) |
| open, 0 sees 0 at `p` | step to `p+1`, become 1 |
| open, 1 sees 1 at `p` | step to `p+3` |
| side, alone | step clockwise, flip colour (the **walker**) |
| corner, alone | colour 0: step clockwise, become 1; colour 1: stay, become 0 |
| side, own 1, a 0 below | right, keep 1 (arrival) |
| side, own 1, a 0 on the left | right, become 0 (the walker leaves) |
| side, own 0, a 1 on the right | down, keep 0 (the marker steps in) |
| side, own 0, a 1 below | down, keep 0 (meeting (1,0): run inwards) |
| side, own 0, a 0 below | right, keep 0 (meeting (0,0)) |
| side, own 1, a 1 below | left, become 0 (meeting (1,1)) |
| anything else | stay |

**One crossing, step by step.**
1. A *run* is the two robots in a column, colour 1 ahead, moving straight.
2. It reaches a wall. The robots split: colour 0 becomes the marker, free on the node next to
   the wall, where it flips its colour every round.
3. Colour 1 becomes the walker. It goes once round the whole boundary, flipping its colour at
   every step, with a one-round delay at a corner it reaches in colour 1.
4. The walker meets the marker again from the other side. On its return, the walker's colour
   is the parity `y mod 2` of the marker's column `y`. The marker's colour is the parity of
   the tour's duration, which is again `y mod 2`.
5. The meeting state is (0,0) when `y` is even and (1,1) when `y` is odd. The next run leaves
   the wall from column `y + 1` or `y − 1` respectively.

**Why it marches on odd grids.** Rotating by π maps column `y` to `n − 1 − y`.
- **When `n` is odd**, the parity of the column swaps on each crossing, and the column of the
  run marches by 2 every round trip.
- **When `n` is even**, the run bounces between two columns.

The march turns at the corners, and in the end every node is visited.

**Checks** (`search/grid-perpetual/check_marker_walker.py`, log `marker_walker.log`, 9 s):
- every odd × odd grid with sides 5..21, square or not, is explored from a run heading north in
  some column;
- the scheduler never has a choice, the robots never form a tower and never swap along an edge,
  so the run is also one of the paper's exclusive model;
- no grid with an even side is explored.

**Lean** (`MobilityMatters/Theorems/GridPerpetualMarkerWalker.lean`, builds in 25 s, axioms
`propext, Classical.choice, Quot.sound`):
- `Mw_rot` (`decide +kernel`, 10 000 cases): the rule commutes with the rotations;
- `stepC_world`, `wstep_toC`, `runC_iter`: every admissible run is the iterate of a step on
  states;
- `per_11`, `cov_11`, `apart_11` (kernel evaluation of one period, 1608 rounds): the start is
  periodic, the period covers the grid, and there is never a tower;
- `mwAlgo_solves_11 : PerpC mwAlgo 11 11`, `mwAlgo_exclusive_11`;
- `not_questionOn_11`: the obligation restricted to the class `{11 × 11}` is **false** in the
  generated model.

## 4. Why the gadget stops on grids with an even side, and what a proof must show

**Parity bookkeeping.** With two colours, a lone walker's colour is a function on `Z/2`.
- **Every such function is affine**, so all the parity bookkeeping of one tour is linear.
- **Walker.** With "alternate and move" walking and any corner rule:
  - if the walker leaves every corner in a fixed colour, the walker's colour on return is
    `y + const`;
  - otherwise it is constant.
- **Marker.** The tour's duration parity is `y + const`. The two sides of length `n` contribute
  `e(a₁) + e(a₃)`, in which `n` cancels.

**Consequence for this family.** The meeting state depends only on `y mod 2`, never on the
grid's parities. The shift `δ` it selects is fixed.
- On a wall of even length, a march needs `δ₀, δ₁` both even and different.
- On a wall of odd length, it needs `δ₀, δ₁` both odd and different.
- Mixed parities end in a bounce.

So within this family, an algorithm marches on N × N only for one parity of N, and the
adversary picks the other. This is an analysis of one family, not a proof. A proof of the
obligation must show that **no** gadget gives the pair a usable memory of its column on the
adversary's grid.

**Plan for a proof** (each step is a lemma in the generated model; grid N × N, N chosen after
the algorithm):

1. **Free robots.** A free robot's view is constant, so every rotation is admissible
   (`okC_of_const`, `nbhdG_lone` exist).
   - *Freeze*: if a robot is free at layer ≥ 3 (distance ≥ 3 from every wall), the scheduler
     keeps it on two nodes of layer ≥ 3. A boundary robot that enters layer 1 is then free and
     is frozen along layer 1. Both are confined: terminal.
   - Port the "freeze" of `GridTwoRobots*.lean` (Lemma 2 there) to rotation frames.
2. **Pairs in the open.**
   - *Same colour*: the views are π-rotations of each other, so the middle point is fixed
     (Theorem 2's phase B, `GridPerpetualTwoOneColour.lean`).
   - *Different colours, adjacent*: the step is `(x, d) ↦ (x + R_d g, d·f)`. If `f ≠ id`, the
     net displacement over a period of `f` is 0. If `f = id`, the pair translates by a fixed
     unit vector or swaps in place.
   - *Towers in the open*: the scheduler separates them (both move) or orients the split
     (one moves).
   - Result: deep in the grid, only **runs** (straight, axis-parallel, a unique state up to
     rotation and translation) travel.
3. **Strip processes.** Near one wall and away from the corners, the dynamics is deterministic
   up to the scheduler's choices for free robots and open towers. Fix a policy that is
   equivariant under translation along the wall and under the grid's rotation group. Then the
   outcome of a run's arrival is one of:
   - a bounded cycle;
   - a drift to a corner;
   - a run back at a fixed offset `δ`;
   - a **split**.
4. **Splits (the step the paper misses).**
   - The marker is free and either stationary, or moved by the scheduler to layer ≥ 3 (then
     step 1 applies).
   - The walker is a lone boundary robot (deterministic, period ≤ 2 in colour), or becomes free
     (then step 1 applies).
   - A tour returns to the marker in a state that is a function of `(y mod 2, m mod 2,
     n mod 2)` only. Prove it with the affine bookkeeping of §4, generalised to every walker
     and corner rule (finitely many, 10⁴ rule choices: a `decide` over the walker's rules is
     feasible).
5. **Macro dynamics.**
   - On N × N, the sequence of middle arrivals is `y ↦ y + δ(y mod 2)` on alternate walls,
     with `δ` independent of N.
   - Choose N's parity so that the column bounces (as in §4). The case analysis is over
     `δ(0), δ(1)` mod 2, plus the corner processes, which emit runs only within a bounded
     distance of a wall.
   - Conclude with the eventual periodicity of the whole (deterministic, finite) run:
     nodes deep in the grid and off the two bounce columns are not visited in the period.
6. **Assembly.** Use `QuestionOn.of_forall`: for each algorithm, take the N × N grid with N
   large and of the bad parity.

**Open risks.**
- Step 4 must cover gadgets with several tours, towers at the wall, and markers at layer 2.
- Step 5 must cover pairs whose meeting state also depends on the scheduler's free choices.
  An algorithm that encodes N's parity some other way would make the theorem **false**.
- The honest status is **open**. A cheaper first experiment: a SAT or brute-force search over
  the ≈ 42 relevant views for a two-colour algorithm that explores **both** 10 × 10 and
  11 × 11 (within the 10 CPU-minute budget, a guided search over the wall views only).

## 5. Rows

- `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1`: STATED ONLY.
  - Note added: the published proof has a gap.
  - `not_questionOn_11`: the obligation is false on the class `{11 × 11}`.
- `optimal_colours_grid_fsync_perpetual_chirality`: STATED ONLY. Unchanged: the second
  conjunct is the obligation above.
