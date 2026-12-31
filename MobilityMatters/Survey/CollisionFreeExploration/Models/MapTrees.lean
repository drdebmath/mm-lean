module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `map_trees` of the family `collision-free-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.CollisionFree

/-- The **axes** of the variant "Labelled trees, with a map, any number of
agents" of the family `collision-free-exploration`, as the survey records
them: `direction = undirected`, `dynamics = static`, `knowledge = map`,
`node-ids = labelled`, `start = simultaneous`, `timing = sync`,
`topology = tree`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_map_trees : CFAxes where
  dynamics := .static
  direction := .undirected
  nodeIds := .labelled
  timing := .sync
  team := .any
  coverage := .each
  knowledge := .map
  vision := .none
  help := .none
  start := .simultaneous
  topology := .tree

/-- The **model** of the variant "Labelled trees, with a map, any number of
agents" of the family `collision-free-exploration`: every agent (or the team)
visits every node and every agent stops, and no two agents are ever on one
node ([Czyzowicz2017Collisionfree], [Bhagat2025Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2017Collisionfree] and their Lean reading**
(hub task 186, 18 Nov 2026; theorem numbers of the 2012 HAL report).

Graph: a tree whose agents "perceive the identifier σ(v)" of their node "and
of all neighbors" (§2, pp. 3-4): `nodeIds := .labelled` (the label of node `v`
is `v + 1`, with the labels of its neighbours), `topology := .tree` (`Σ deg +
2 = 2n`, connected, proper ports).

Knowledge: the map of the tree and the agent's own start node (§2, p. 4):
`knowledge := .map` (`know`).

Agents and start: `1 ≤ k ≤ n` agents on distinct nodes, starting together (§2,
p. 5): `team := .any` admits `2 ≤ k ≤ n` (`TeamOk`); `k = 1` is a trivial case
of the upper bound, and the lower bound uses `k = n`. `start := .simultaneous`
(every wake-up round is 0).

Goal: every agent visits every node and returns to its start node, with no two
agents on one node in a round (§2, p. 4): `coverage := .each`, `NoCollision`,
`AllStop` at the start node (labelled nodes). Time: the route length (§2, p.
4: the agent "does not move in any round r > l"): `SettledBy`.

Rows: the result (Proposition 3.1, Theorem 3.2, p. 8: time exactly `nΔ(T)` )
is FAITHFUL. The lower bound and the time optimality are a DIFFERENCE: Theorem
3.2 bounds the time of `n` agents by `nΔ(T)` from below on every tree; the
rows keep `Ω(nΔ)` with the growth clause (`NeedsOmegaTimeT`, `_growth_time_lb`
of `scripts/formalize.py` ), not the exact per-tree constant. -/
noncomputable def model_map_trees : Model :=
  assemble axes_map_trees familyGoal

end MobilityMatters.Survey.CollisionFreeExploration.Models
