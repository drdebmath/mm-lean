module

public import MobilityMatters.Formalization.Bound.ObliviousExploration.RingRandomizedSsync
public import MobilityMatters.Survey.ObliviousExploration.Rows.Shared.RandomizedFourSmall

@[expose] public section
/-!
# Row of `ring-randomized-ssync`: four probabilistic robots explore the rings of 5 to 8 nodes

Hub task #6093; the row is stated over the generated model `Models.model_ring_randomized_ssync`
(audit #298, engine #829).

| Source | Lean | Status |
|---|---|---|
| [Devismes2010Small] Theorem 5, p. 5 (Theorems 1-4 for `n = 5, 6, 7, 8`): four probabilistic robots explore every ring of `4 < n ≤ 8` nodes, fair SSYNC scheduler | `obligation_Devismes2010Small_ring_randomized_ssync_1_at_model` (through `four_robots_explore`) | PROVED |
| the same: termination in finite *expected* time (§2, p. 2) | -- | NOT FORMALISED (the model's goal is termination with probability 1) |
| [Devismes2010Small] Algorithm 1, literally | -- | NOT FORMALISED (see the deviations) |

No start class and no ring size of the row is excluded.  The class is inhabited (the ring of five
nodes; part of `ClaimOn`).

**Declared deviations.**  The row asks for the existence of a program, and `program` is a variant of
Algorithm 1, not a transcription.
* Every move is a *Try to move* (one fair bit); in the paper the isolated robots of lines 2-6 and
  the arrow tail move deterministically.
* The 4-segment, 3-segment, unique 2-segment, arrow, and `n = 6` (Figure 2) cases follow the paper.
  For two 2-segments the neighbours of the largest hole move into it for `n = 8` too, and the
  towers that arise on eight nodes from four isolated robots are dissolved by one rule (`fwd`)
  instead of the automaton of Figures 4 and 5.
* The program reads only the weak multiplicity (none, one, several), as in the paper; the model
  offers exact counts.  The adversary chooses the orientations, so also the direction in a
  symmetric view.

**Proof.**
1. `okAt` is a finite check on the placements `0, x, y, z` (one robot at the origin; `n³ ≤ 512` per
   ring, evaluated by the kernel): the invariant `inv` holds in every round whichever subset of the
   robots moves, the nodes that may be unvisited (`unvAt`) are tracked by the configuration, every
   move of a single robot lowers `rank`, and in a configuration without a mover every node is
   visited.  `facts` transfers it to every configuration, by translation.
2. `potential`: with `W = 16¹² - 16^(12 - rank)`, whenever the adversary activates a robot that tries
   to move, the outcome "only this robot moves" (probability `1/16`) makes the mean of `W` drop.
3. `ae_eventually_not`: hence the expected number of such rounds is finite, against every adaptive
   strategy, and by Borel-Cantelli almost surely there are finitely many.  In a fair run there is
   then no mover from some round on, so the robots have stopped and every node is visited.

**Files.**  The program and its proof are in `Rows/Shared/RandomizedFourSmall.lean` (same names and
namespace); this file has the row.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RowsRingRandomizedSsync

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.RingRandomized

/-- **The survey row, over the generated model.** -/
theorem obligation_Devismes2010Small_ring_randomized_ssync_1_at_model :
    Claims.oblivious_exploration.obligation_Devismes2010Small_ring_randomized_ssync_1_at_model := by
  refine ⟨program, ?_, ?_, ?_, ?_, ⟨⟨5, by omega⟩, ⟨by decide, by decide⟩, by decide, by decide⟩, ?_⟩
  · exact fun _ => le_refl 4
  · trivial
  · trivial
  · trivial
  · exact fun w _ hw => four_robots_explore w hw

end MobilityMatters.Survey.ObliviousExploration.RowsRingRandomizedSsync
