module

public import MobilityMatters.Survey.CollisionFreeExploration.Labelled
public import MobilityMatters.Survey.CollisionFreeExploration.PolynomialRow
public import MobilityMatters.Survey.CollisionFreeExploration.MapTrees
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ColourZero

@[expose] public section

/-!
# Collision-free exploration: the "no pebbles" colour-optimality rows

[Czyzowicz2017Collisionfree] (Theorem 3.2 p. 9 / Proposition 3.1, Theorem 4.1 p. 14,
Theorem 4.2 p. 16): the agents of the three variants below use no pebbles (the survey's
"No pebbles"), and the survey records the colour count `0` as optimal.  Each row is
`ColourComplexityIs M 0` over the generated model of its variant.

**Where the bound comes from.** The upper half is the algorithm of the proved result row of
the same variant, taken from that theorem's witness, with its admitted instance and its
correctness reused at term level.  Its colour count is `0` because the model
(`Assemble/CollisionFree.lean`, `Admissible`) requires `alg.colours = 0` of every admissible
algorithm when the variant gives no help (`help := .none`, as in all three variants); the
algorithms themselves also set `colours := 0` (`Flow.flowAlg`, `MapTrees.mapAlg`, checked
below by `rfl`).  The lower half `0 ≤ colours` is trivial.  No new mathematics.  The bridge
`colourComplexity_zero_of_claimT` lives in `Lemmas/ColourZero.lean` (hub task 456) and is
re-exported here under its old name.

| Source | Lean name | Status |
|---|---|---|
| Thm 4.2 (labelled graphs), "No pebbles" | `obligation_optimal_colours_labelled` (from `PolynomialRow.obligation_Czyzowicz2017Collisionfree_labelled_0`) | PROVED |
| Thm 4.1 (labelled trees), "No pebbles" | `obligation_optimal_colours_labelled_trees` (from `Labelled.obligation_Czyzowicz2017Collisionfree_labelled_trees_0`) | PROVED |
| Prop. 3.1 / Thm 3.2 (trees with a map), "No pebbles" | `obligation_optimal_colours_map_trees` (from `MapTrees.obligation_Czyzowicz2017Collisionfree_map_trees_0`) | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.NoPebbleColourRows

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

/-- The algorithms of the three result rows use no pebble colours. -/
theorem flowAlg_colours (σ : Flow.Sched) : (Flow.flowAlg σ).colours = 0 := rfl

theorem mapAlg_colours : MapTrees.mapAlg.colours = 0 := rfl

/-- **Every admissible algorithm of a variant without help uses `0` colours.** -/
theorem colours_eq_zero (axes : CFAxes) (goal : CFGoal) (hhelp : axes.help = .none)
    (alg : (assemble axes goal).Algo) : (assemble axes goal).colours alg = 0 :=
  alg.2.2 hhelp

/- **From a result row to the colour-optimality row**: the one copy is
`ColourZero.colourComplexity_zero_of_claimT` (`Lemmas/ColourZero.lean`); the old name
`NoPebbleColourRows.colourComplexity_zero_of_claimT` keeps resolving through this `export`. -/
export MobilityMatters.Survey.CollisionFreeExploration.ColourZero
  (colourComplexity_zero_of_claimT)

/-- **Row `labelled`, "No pebbles" is optimal** [Czyzowicz2017Collisionfree, Theorem 4.2]. -/
theorem obligation_optimal_colours_labelled :
    Claims.collision_free_exploration.obligation_optimal_colours_labelled
      model_labelled model_labelled_assumptions :=
  colourComplexity_zero_of_claimT axes_labelled familyGoal rfl
    PolynomialRow.obligation_Czyzowicz2017Collisionfree_labelled_0

/-- **Row `labelled-trees`, "No pebbles" is optimal** [Czyzowicz2017Collisionfree,
Theorem 4.1]. -/
theorem obligation_optimal_colours_labelled_trees :
    Claims.collision_free_exploration.obligation_optimal_colours_labelled_trees
      model_labelled_trees model_labelled_trees_assumptions :=
  colourComplexity_zero_of_claimT axes_labelled_trees familyGoal rfl
    Labelled.obligation_Czyzowicz2017Collisionfree_labelled_trees_0

/-- **Row `map-trees`, "No pebbles" is optimal** [Czyzowicz2017Collisionfree,
Proposition 3.1, Theorem 3.2]. -/
theorem obligation_optimal_colours_map_trees :
    Claims.collision_free_exploration.obligation_optimal_colours_map_trees
      model_map_trees model_map_trees_assumptions :=
  colourComplexity_zero_of_claimT axes_map_trees familyGoal rfl
    MapTrees.obligation_Czyzowicz2017Collisionfree_map_trees_0

end MobilityMatters.Survey.CollisionFreeExploration.NoPebbleColourRows
