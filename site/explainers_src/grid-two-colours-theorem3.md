# Two robots, two colours: a counterexample to a three-colour lower bound

How many colours do two robots need to explore a grid for ever? A published theorem says three. The library contains a two-colour algorithm, and Lean proves that it explores every grid with at least two rows and two columns. This page shows the algorithm at work on a small grid, states exactly what is proved, and says what is only supported by simulation.

## The claim and its source

Quentin Bramas, Pascal Lafourcade and Stéphane Devismes, *Optimal exclusive perpetual grid exploration by luminous myopic opaque robots with common chirality*, Theoretical Computer Science 977 (2023) 114162, study robots on a finite grid:

- **Rounds.** All robots act in every round (FSYNC).
- **Memory.** A robot remembers nothing except the colour of its light, which it may change each round.
- **View.** A robot sees its own node and its four neighbours (visibility 1): a wall, an empty node, or a robot and its colour.
- **Orientation.** Robots agree on clockwise (common chirality), but have no common north.
- **Goal.** Every node is visited infinitely often.

Theorem 3 of the paper (page 19) states that two robots with two colours cannot do this with visibility 1. The paper's algorithm with two robots and three colours (Theorem 5) is therefore presented as optimal in colours, and the survey records "three colours, for two robots".

## The example: the 2 × 3 grid

The algorithm is a table of 30 entries. Each entry reads four things: how many walls the robot sees (none, one on a side, two in a corner), where the other robot is, the robot's own colour and the other robot's colour. It answers with a new colour and a move.

Here is the run on the grid with two rows and three columns. A digit is a robot showing that colour; a dot is an empty node. The start has colour 0 in the top-left corner and colour 1 to its right.

```
round 0    round 1    round 2    round 3    round 4    round 5    round 6
 0 1 .      . 0 0      . . .      . . .      . . .      0 0 .      0 1 .
 . . .      . . .      . 0 0      . 1 0      0 0 .      . . .      . . .
```

Round by round:

| Round | What the robots see | What they do |
|---|---|---|
| 0 | The corner robot (colour 0) sees colour 1 beside it; the other is on a side and sees colour 0. | Both step right; the second robot turns to colour 0. |
| 1 | Two robots of colour 0, one in the top-right corner. | Both step down. |
| 2 | Two robots of colour 0 on the bottom row. | Neither moves; the left one turns to colour 1. |
| 3 | Colour 1 beside colour 0, with the corner robot on the right. | Both step left; colour 1 turns back to 0. |
| 4 | Two robots of colour 0, one in the bottom-left corner. | Both step up. |
| 5 | Two robots of colour 0 on the top row. | Neither moves; the right one turns to colour 1. |

Round 6 is round 0 again, so the run repeats with period 6. In one period the pair occupies all six nodes, so every node is visited infinitely often.

The second colour does one job here. When both robots show colour 0, the pair cannot tell whether it has just arrived or is about to leave. One round of standing still, with one robot switching to colour 1, records that, and the pair then moves on along the wall.

This trace was produced by the project's Python simulator from the same 30-entry table that the Lean file contains (the two tables were compared entry by entry). The trace is an illustration; the proof is the Lean theorem below.

## The table in Lean

```lean-ref
MobilityMatters/Theorems/GridPerpetualTwoColourTable.lean :: tab
```

The four arguments are the number of walls, the position of the other robot, the robot's own colour and the other's colour. The answer is a pair: the new colour and a move code. A missing entry is a view that never occurs in a run.

A table written in terms of "right" and "down" only makes sense if it does not depend on how the robot's compass is turned. The next lemma checks that, for all views at once:

```lean-ref
MobilityMatters/Theorems/GridPerpetualTwoColourTable.lean :: Rw_rot
```

## Why it works on every grid

On larger grids the run is longer and the two robots do not stay side by side. On the 3 × 3 grid, for example, the pair separates after round 3:

```
round 3    round 4    round 5    round 6
 . . .      . . .      . . .      . . .
 . . .      . 1 .      . 1 1      . . 1
 . 1 1      . . 0      . . .      . . 1
```

In round 4 the robots are diagonal neighbours. With visibility 1, neither sees the other: each acts alone for one round, and they meet again in round 5. The whole run on the 3 × 3 grid has period 32 and covers all nine nodes.

The Lean proof does not simulate grid by grid. It describes the run as a sequence of *tours*: stretches that take the pair from one named state to another and occupy a known set of nodes on the way. Tours compose, and a quarter turn of the grid carries one tour to another, so a few tours along a wall and around a corner are enough for every size.

```lean-ref
MobilityMatters/Theorems/GridPerpetualTwoColourTableSolves.lean :: twoColAlgo_solves
```

Read the statement as: for every grid with `m ≥ 2` rows and `n ≥ 2` columns, the algorithm `twoColAlgo` explores perpetually (`PerpC`), whatever rotation the scheduler gives each robot in each round.

## What this refutes

The survey's lower bound is generated as a Lean statement over the model of this variant: no algorithm with exactly two robots and at most two colours meets the goal on every grid it admits. The library proves the negation.

```lean-ref
MobilityMatters/Survey/ExplorationLuminous/GeneratedGridPerpetualRefute.lean :: not_lb_colours_chirality
```

The positive form says the same thing directly: two robots and two colours suffice.

```lean-ref
MobilityMatters/Survey/ExplorationLuminous/GeneratedGridPerpetualRefute.lean :: two_colours_chirality
```

## What is proved, and what is not

**Proved in Lean.** The generated survey row is false in the library's model, and so is the row that calls three colours optimal. In that model each grid has one designated start, and two robots may stand on the same node.

**Supported by simulation, not proved.** The paper's model is stricter in two ways: robots may never share a node or swap along an edge, and an algorithm must work from every placement of a local start pattern. Simulation on every grid with sides from 2 to 24, from every placement of "colour 0 next to colour 1", found that the table never makes two robots meet on a node, never swaps them, never moves at a symmetric view, and always reaches a cycle covering the grid. This indicates that the counterexample also lives in the paper's model. It is evidence, not a proof, and the library does not claim more.

**Where the published argument seems to stop.** The paper's proof (pages 19 to 21) follows the pair after it reaches a wall and considers three behaviours: staying in a bounded box, leaving the wall straight back, or following the wall to a corner. It does not treat a pair that splits, with one robot leaving the other behind. The 3 × 3 run above shows a split of that kind, and the table depends on such splits on larger grids.

**Not affected.** The paper's Theorem 1 (one robot cannot explore) is proved in the library for this variant. Its Theorem 2 (two robots with one colour cannot explore, for any visibility) is proved in the library for visibility 2 only; the visibility 1 case has not been carried over. So the library shows that two colours suffice for two robots, and does not yet show in Lean that one colour is not enough at visibility 1. The paper's Theorem 4 (three robots with one colour) is a proof sketch in the source and is not stated in Lean.

The survey entry has not been changed. A correction to what the survey says about a published theorem is the survey authors' decision.
