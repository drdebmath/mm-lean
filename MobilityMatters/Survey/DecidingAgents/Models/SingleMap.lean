module

public import MobilityMatters.Assemble.DecidingAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.DecidingAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `single_map` of the family `deciding-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.DecidingAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents

/-- The **axes** of the variant "One agent with a map" of the family
`deciding-agents`, as the survey records them: `communication = local`,
`direction = undirected`, `dynamics = static`, `ids = unique`,
`knowledge = map`, `team = single`, `timing = sync`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_single_map : DecideAxes where
  certificate := .none
  communication := .local_
  direction := .undirected
  dynamics := .static
  ids := .unique
  knowledge := .map
  nodeMemory := .none
  team := .single
  timing := .sync

/-- The **model** of the variant "One agent with a map" of the family
`deciding-agents`: every agent decides; on a yes-instance all say yes, on a
no-instance some agent says no, for every assignment of identifiers
([Fraigniaud2017Decidability]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Fraigniaud2017Decidability] §4 (pp. 12-14), class
MAD1^map, and their Lean reading** (hub task 192, 18 Nov 2026).

Team: one agent (`Team.ok .single`, k = 1).

Map: the map is the labelled graph `c.g` itself (by `knowOf`, whose map field
holds `some c.g`; with the start node withheld); the agent never reads node
indices, so this is the paper's "isomorphic copy of the underlying graph" (p.
13). Thm 4.3's "MAD1^map = Δ1" is a source error in arXiv v1: view-equivalent
starts need not be automorphic (`mapCheckG`, see
`Proofs.mapCheck_no_uniform_decision` of the family).

Rounds: synchronous; the view in a round is the triple of degree, entry port
and the empty set of co-located agents (Lemma 3.1, p. 7); no node marks;
decisions are final; time and memory are read only as finite; fault budget 0.

Engine findings: D1 (`InstanceOk` admits multigraphs: the restated rows carry
`w.c.g.Simple` as a hypothesis), D2 (`Algo = Problem → Program`: impossibility
rows fix the problem), D3 (problems read no identifiers; no computability
requirement), and D4 (the goal is `DSolves` of the engine). -/
noncomputable def model_single_map : Model :=
  assemble axes_single_map familyGoal

/-- The team belongs to the instance (the assembler reads it there). -/
theorem model_single_map_teamAt (u : model_single_map.Algo) (w : model_single_map.World) :
    model_single_map.teamAt u w = model_single_map.team w := rfl

end MobilityMatters.Survey.DecidingAgents.Models
