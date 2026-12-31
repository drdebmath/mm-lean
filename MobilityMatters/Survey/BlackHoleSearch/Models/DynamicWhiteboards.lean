module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Assemble.BlackHoleDynamic
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `dynamic_whiteboards` of the family `black-hole-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BlackHole

/-- The **axes** of the variant "Dynamic graphs with whiteboards" of the
family `black-hole-search`, as the survey records them:
`appearance = initial`, `direction = undirected`, `dynamics = 1-interval`,
`faults = none`, `marking = whiteboards`, `timing = sync`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_dynamic_whiteboards : BlackHoleAxes where
  appearance := .initial
  direction := .undirected
  dynamics := .oneInterval
  faults := .none
  knowledge := .none
  marking := .whiteboards
  timing := .sync
  topology := .arbitrary

/-- The **model** of the variant "Dynamic graphs with whiteboards" of the
family `black-hole-search`: in synchronous rounds on a 1-interval connected
graph (the adversary removes at most one edge per round), starting at a safe
home base, some agent terminates reporting a path to the black hole, and every
agent that terminates reports one (weak termination and soundness,
[DiLuna2025DynamicBHS] Def. 1; `BlackHoleDynamic.SolvedBy` ).

The model is
`Assemble.BlackHoleDynamic.assemble { knowledge := .none, marking := .whiteboards, sensing := .blind, topology := .arbitrary, missing := 1 } MobilityMatters.Assemble.BlackHoleDynamic.dynGoal`
(routed by `VARIANT_MODELS`; it does not read the axes above); it is the model
the survey's claims of the variant are stated over.

**The assumptions of [DiLuna2025DynamicBHS] and [Kaur2026Dynamic] and their
Lean reading** (hub task 340; engine `Assemble/BlackHoleDynamic.lean`,
accepted in the ruling of 6 Dec 2026).

Synchronous rounds on a 1-interval connected graph: in every round the
adversary removes at most one edge (`missing := 1`) and the round's graph
stays connected (`Admissible`). D4: the footprint is the oriented ring of
`n >= 3` nodes, or any port graph without loops whose footprint is connected.

D5 knowledge: on the ring the agents know n (`knowledge := .size`,
[DiLuna2025DynamicBHS]); with whiteboards they know neither n nor the graph
(`knowledge := .none`, [Kaur2026Dynamic]). The axes above record the survey's
`knowledge` default only; the routed model fixes the knowledge of the source.

E2: the O(log n) memory and board size of the sources are text only (`bits =
0`). E3: identifiers come from `init i`. E4: knowledge `none` keeps the port
bound D, so lower bounds hold against agents that know D. E8: terminated mates
are invisible. E9: the team is constant per algorithm.

Pebbles (`tokens`): a node holds a count of pebbles and each agent a held
count, budget 1, applied in identifier order. D3 sensing: `seeing` (missing
edges are visible) on the ring, `blind` with whiteboards. D7 goal: weak
termination together with soundness (`WSolved` and `Sound`,
[DiLuna2025DynamicBHS] Def. 1).

D6 departure: the operations on whiteboards and pebbles at a node are applied
in the fixed identifier order; the sources ask for "fair mutual exclusion",
whose order the adversary may choose. The fixed order favours upper bounds;
lower-bound rows must not rely on it. -/
noncomputable def model_dynamic_whiteboards : Model :=
  MobilityMatters.Assemble.BlackHoleDynamic.assemble { knowledge := .none, marking := .whiteboards, sensing := .blind, topology := .arbitrary, missing := 1 } MobilityMatters.Assemble.BlackHoleDynamic.dynGoal

end MobilityMatters.Survey.BlackHoleSearch.Models
