# Three oblivious robots and the 2 × 2 grid: a record, not a paper

The survey records that three oblivious robots explore every grid and stop, and that three is optimal. Lean proves that no algorithm with three robots works on the grid with two rows and two columns. This is not an error in the paper: the paper proves that very fact itself and excludes the 2 × 2 and 3 × 3 grids from its three-robot result. What is false is the survey's structured record, which dropped the exceptions. This page explains the difference and what exactly is proved.

## The claim and its source

Stéphane Devismes, Anissa Lamani, Franck Petit, Pascal Raymond and Sébastien Tixeuil, *Terminating exploration of a grid by an optimal number of asynchronous oblivious robots*, The Computer Journal 64(1):132–154, 2021 (DOI 10.1093/comjnl/bxz166; first as *Optimal grid exploration by asynchronous oblivious robots*, SSS 2012; arXiv:1105.2461). Theorem numbers and pages below are those of arXiv v3 (2012). The model:

- **Robots.** Anonymous, uniform and oblivious: a robot remembers nothing between cycles.
- **View.** A robot sees the whole grid, up to its symmetries (no orientation, no chirality), with the multiplicity of every node. The impossibility results assume strong multiplicity detection (exact counts); the algorithms need only weak detection.
- **Scheduler.** Impossibility results are proved in ATOM (atomic Look–Compute–Move cycles, fair); algorithms work in CORDA (fully asynchronous). An impossibility in ATOM therefore also holds in CORDA.
- **Goal.** From every towerless start, the robots visit every node and eventually stop moving forever.

The paper's abstract says it plainly: "except in two particular cases, 3 robots are necessary and sufficient to deterministically explore a grid of at least three nodes. The optimal number of robots for the two remaining cases is: 4 for the (2, 2)-Grid and 5 for the (3, 3)-Grid." The individual results are:

| result (arXiv v3) | statement |
|---|---|
| Theorem 1 (p. 5) | two robots cannot explore any grid of at least three nodes |
| Theorem 2 (p. 6) | three robots cannot explore the (2, 2)-grid (quoted from Devismes, Petit and Tixeuil, via the ring of four nodes) |
| Theorems 3–4 | four robots cannot deterministically explore the (3, 3)-grid |
| Theorems 5–6 | three robots explore every (i, j)-grid with j > 3, and the (2, 3)-grid, in CORDA |
| Theorem 7 | five robots explore the (3, 3)-grid |

## What the survey records

The survey's entry for this variant (*Grids, ASYNC, terminating*) has a prose summary that keeps the exceptions: "Three robots explore any grid with at least three nodes (four for 2×2, five for 3×3), which is optimal." But its structured record, from which the project generates Lean statements, has the result "3 agents" (role "best") with no precondition, and the optimality "tight: three". Read as written, those two fields say that one algorithm with three robots solves every grid of the variant, including the 2 × 2 grid.

## The example: the 2 × 2 grid

The 2 × 2 grid is a ring of four nodes. Start three robots on three of them (R is a robot, a dot an empty node):

```
 R R
 . R
```

Every robot is oblivious, so a stopped configuration could also be a start; that is why a terminating algorithm must end with a tower (two robots on one node). The paper's Theorem 2 shows that on four nodes, three robots cannot both build that tower and be sure that all four nodes were visited, against every fair schedule and every choice of frames.

The Lean proof does not follow the paper's argument. Up to the eight symmetries of the grid, a robot can see only seven different views (a tower of three; a tower and one robot, seen from either; three robots and a hole, seen from a robot beside the hole or from the robot opposite it; a tower and a robot on the opposite node, seen from either). The adversary chooses each robot's frame so that it sees a fixed representative of its view's class, so any algorithm behaves like one of 3^7 = 2187 tables: in each class, stay or step to one of two neighbours. A case tree with 39 leaves covers all of them, and each leaf carries an explicit fair execution, a finite prefix followed by a cycle repeated for ever, in which some node is never visited or the robots never stop. The kernel checks each execution. The tree and executions were found by a short computer search, but the Lean file holds them as data, so the proof does not depend on the search.

## What is proved in Lean

Every three-robot algorithm fails on the 2 × 2 grid from the start above, in the generated model of the variant:

```lean-ref
MobilityMatters/Survey/ObliviousExploration/GridTwoByTwo.lean :: twoByTwo_fails
```

The model gives the robots the full view and strong multiplicity, and reads the variant's asynchronous scheduler as fair atomic rounds. Robots in this model are at least as strong as in the paper, and the scheduler is no stronger than the paper's ATOM, so the result is a formal proof of the paper's Theorem 2 for deterministic robots, not a different statement.

Combined with Theorem 1 (two robots fail on every grid of at least three nodes, also proved in the generated model), it gives the negations of the two records as first generated:

```lean-ref
MobilityMatters/Survey/ObliviousExploration/GridTwoByTwo.lean :: result_grid_false
```

```lean-ref
MobilityMatters/Survey/ObliviousExploration/GridTwoByTwo.lean :: optimal_grid_false
```

The first says that no algorithm with at most three robots solves every grid the model admits; the second, that the agent complexity of the variant is not three.

## What kind of refutation this is

The project counts a refutation only when the claim is false for a mathematical reason, not because a formal model cannot express it. Here the 2 × 2 grid is a grid with at least three nodes, inside the range the record itself names, and three robots really cannot explore it, by the paper's own Theorem 2. So the negation is a genuine fact. But it refutes **only the survey's structured record**: not the paper, which states the exceptions, and not the survey's prose summary, which repeats them. It is an omitted precondition in data entry.

The tracker therefore records both stages. Rows 21 (`obligation_Devismes2012Grid_grid_0`) and 23 (`obligation_optimal_agents_grid`) were marked **NEGATION PROVED** on 5 November 2026 for the record as first generated. On 19 November 2026 both rows were **restated** on the class of grids other than 2 × 2 and 3 × 3; in that corrected form they are **STATED ONLY**. The two theorems above keep the unrestricted statements, as a record of why the restatement was needed.

## What is not proved

- The corrected claim, three robots on every grid other than 2 × 2 and 3 × 3 (Theorems 5–6 of the paper, a three-phase algorithm with some twenty kinds of configuration), is not formalised. The model is known not to be empty: a small three-robot algorithm that explores the 1 × 4 grid is proved correct, but it is not the paper's algorithm.
- The 3 × 3 grid (four robots fail, Theorem 4, proved in the paper with the help of model checking) is not formalised.
- The paper's Theorem 2 also covers probabilistic robots; the Lean proof is for deterministic ones.
- The lower bound of two robots (row 22) is proved in the generated model and is not affected.

## Further reading

The survey rows of this family, with their status, are listed on the site's page of [false results](../false-results.html).
