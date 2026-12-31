module

public import MobilityMatters.Survey.CollisionFreeExploration.Graphs
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ColourZero

@[expose] public section

/-!
# Collision-free exploration, `map-graphs`: the "no pebbles" colour-optimality row

Hub task 408 (follow-up #359 of audit #185, R12: FAITHFUL).  Variant `map_graphs` (labelled
graphs, agents with a map, simultaneous start, synchronous), model `Models.model_map_graphs`.

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2017Collisionfree] Prop. 3.3 / Thm 3.4 p. 9 (printed; PDF p. 10), survey "No pebbles." | `obligation_optimal_colours_map_graphs` | PROVED |

**Where the bound comes from.** The upper half is the algorithm of the proved result row of the
variant, `Graphs.map_graphs_finite` (the phase algorithm with
the reversible depth-first schedule, `Flow.flowAlg Graphs.dfsSched`), with its admitted instance
and its correctness reused at term level.  Its colour count is `0` because the model
(`Assemble/CollisionFree.lean`, `Admissible`) requires `alg.colours = 0` of every admissible
algorithm when the variant gives no help (`help := .none`).  The lower half `0 ≤ colours` is
trivial.  No new mathematics; the route is the one the audit #185 (R12) names.

Deviations relied on: none beyond those of the result row (its time bound `O(n Δ*)` was lost by
the generator; this row reads no time).

`colourComplexity_zero_of_claimT` is the family lemma `ColourZero.colourComplexity_zero_of_claimT`
(`Lemmas/ColourZero.lean`, hub task 456), re-exported here under its old name
`RowsMapGraphs.colourComplexity_zero_of_claimT`.  `Graphs.lean` is the solver file of the family's
labelled-graph variants (`graph_solvable`, `dfsSched_cov`); it also hosts the result row of
`map-graphs`, which this row is a corollary of, as the audit ruling states.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.RowsMapGraphs

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

/- **From a result row to the colour-optimality row**: the one copy is
`ColourZero.colourComplexity_zero_of_claimT` (`Lemmas/ColourZero.lean`); the old name
`RowsMapGraphs.colourComplexity_zero_of_claimT` keeps resolving through this `export`. -/
export MobilityMatters.Survey.CollisionFreeExploration.ColourZero
  (colourComplexity_zero_of_claimT)

/-- **Row `map-graphs`, "No pebbles" is optimal** [Czyzowicz2017Collisionfree, Proposition 3.3,
Theorem 3.4]: some algorithm with zero pebble colours meets the goal in every instance it admits,
and no algorithm uses fewer. -/
theorem obligation_optimal_colours_map_graphs :
    Claims.collision_free_exploration.obligation_optimal_colours_map_graphs
      model_map_graphs model_map_graphs_assumptions :=
  colourComplexity_zero_of_claimT axes_map_graphs familyGoal rfl
    Graphs.map_graphs_finite

end MobilityMatters.Survey.CollisionFreeExploration.RowsMapGraphs
