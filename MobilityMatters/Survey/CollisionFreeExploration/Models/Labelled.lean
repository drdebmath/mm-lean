module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `labelled` of the family `collision-free-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.CollisionFree

/-- The **axes** of the variant "Labelled graphs, no knowledge, any number of
agents" of the family `collision-free-exploration`, as the survey records
them: `direction = undirected`, `dynamics = static`, `node-ids = labelled`,
`start = simultaneous`, `timing = sync`. The axes the variant does not record
are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_labelled : CFAxes where
  dynamics := .static
  direction := .undirected
  nodeIds := .labelled
  timing := .sync
  team := .any
  coverage := .each
  knowledge := .none
  vision := .none
  help := .none
  start := .simultaneous
  topology := .arbitrary

/-- The **model** of the variant "Labelled graphs, no knowledge, any number of
agents" of the family `collision-free-exploration`: every agent (or the team)
visits every node and every agent stops, and no two agents are ever on one
node ([Czyzowicz2017Collisionfree], [Bhagat2025Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2017Collisionfree] and their Lean reading**
(hub task 185, 19 Nov 2026; theorem numbers of the 2012 HAL report).

Graph: any connected network; the agents "do not receive any information about
the network" (§4, p. 11): `topology := .arbitrary`, `knowledge := .none`
(`know` gives no size and no map).

Labels: the nodes have "unique identifiers in {1,...,n}", and an agent
perceives the identifier of its node "and of all neighbors" (§2, pp. 3-4):
`nodeIds := .labelled` (the label of node `v` is `v + 1`, with the labels of
its neighbours by port).

Agents and start: `1 ≤ k ≤ n` agents at distinct nodes, which do not know `k`
nor the other agents' starts, and start together in round 1 (§2, pp. 4-5):
`team := .any` admits `2 ≤ k ≤ n` (`TeamOk`); `k = 1` is a trivial case of the
upper bounds, and the lower bounds use `k = n` (as ruled in hub task 186).
`start := .simultaneous` (every wake-up round is 0). The agents "cannot
communicate" (p. 2): `help := .none`, `colours = 0`, `vision := .none`.

Goal: no two agents on one node at the end of a round, every agent visits
every node, returns to its start node and decides that the exploration is
completed (§2, p. 4): `coverage := .each`, `NoCollision`, `AllStop` at the
start node (labelled nodes). Time: the route length (§2, pp. 4-5: the agent
"does not move in any round r > l"), worst case over the placements:
`SettledBy`, the rows quantify over every admitted instance.

Rows: the result (Theorem 4.2, p. 15: strategies of length `O(n^5 log n)` ) is
FAITHFUL. The lower bound (Theorem 3.2, p. 8, on a star; an argument about
strategies, so it holds without a map) is a DIFFERENCE: the row keeps `Ω(n^2)`
with the growth clause (`NeedsOmegaTimeT`), not the exact `n(n - 1)` of the
star. The time optimality is a gap (no declaration), and the open question,
which names no target bound, is NOT STATED (`OPEN_NOT_STATED` of
`scripts/formalize.py` ). -/
noncomputable def model_labelled : Model :=
  assemble axes_labelled familyGoal

end MobilityMatters.Survey.CollisionFreeExploration.Models
