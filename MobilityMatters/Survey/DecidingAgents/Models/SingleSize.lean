module

public import MobilityMatters.Assemble.DecidingAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.DecidingAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `single_size` of the family `deciding-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.DecidingAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents

/-- The **axes** of the variant "One agent that knows $n$" of the family
`deciding-agents`, as the survey records them: `communication = local`,
`direction = undirected`, `dynamics = static`, `ids = unique`,
`knowledge = size`, `team = single`, `timing = sync`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 0`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
def axes_single_size : DecideAxes where
  certificate := .none
  communication := .local_
  direction := .undirected
  dynamics := .static
  ids := .unique
  knowledge := .size
  nodeMemory := .none
  team := .single
  timing := .sync

/-- The **model** of the variant "One agent that knows $n$" of the family
`deciding-agents`: every agent decides; on a yes-instance all say yes, on a
no-instance some agent says no, for every assignment of identifiers
([Fraigniaud2017Decidability]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Fraigniaud2017Decidability] §4 (pp. 12-14), class
MAD1^#nodes, and their Lean reading** (hub task 192, 18 Nov 2026).

Team: one agent (`Team.ok .single`, k = 1).

Size: the agent is told n = `c.g.n` (`knowOf`, `size := some c.g.n`; p. 13:
"the oracle #nodes is equivalent to having the size").

Rounds: synchronous; the view in a round is the triple of degree, entry port
and the empty set of co-located agents (Lemma 3.1, p. 7); no node marks;
decisions are final; time and memory are read only as finite; fault budget 0.

Engine findings: D1 (`InstanceOk` admits multigraphs: the restated rows carry
`w.c.g.Simple` as a hypothesis), D2 (`Algo = Problem → Program`: impossibility
rows fix the problem), D3 (problems read no identifiers; no computability
requirement), and D4 (the goal is `DSolves` of the engine). -/
noncomputable def model_single_size : Model :=
  assemble axes_single_size familyGoal

/-- The team belongs to the instance (the assembler reads it there). -/
theorem model_single_size_teamAt (u : model_single_size.Algo) (w : model_single_size.World) :
    model_single_size.teamAt u w = model_single_size.team w := rfl

end MobilityMatters.Survey.DecidingAgents.Models
