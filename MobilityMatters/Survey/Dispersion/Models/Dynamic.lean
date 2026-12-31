module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal
public import MobilityMatters.Assemble.GraphAgents.DynCap
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.OneInterval
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Dispersion.Models.Common

@[expose] public section

/-!
# The model of the variant `dynamic` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Dynamic graphs (1-interval connected)" of the
family `dispersion`, as the survey records them: `communication = local`,
`count = k-le-n`, `direction = undirected`, `dynamics = 1-interval`,
`faults = none`, `ids = unique`, `timing = sync`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_dynamic : GraphAgentAxes where
  dynamics := .oneInterval
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .local
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .arbitrary
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Dynamic graphs
(1-interval connected)" of the family `dispersion`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_dynamic : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Dynamic graphs (1-interval connected)" of
the family `dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Kshemkalyani2020Dynamic] and their Lean reading** (hub
task 205, ruling of 19 Nov 2026): §II pp. 3-4, Thm 1 p. 4.

Graphs: round graphs G t ⊆ footprint H, each connected
(`Dynamics.OneInterval`); a move goes through the footprint port and only if
that edge is present (capMove). Fixed footprint ports (engine finding
GA-cap-ports, #205 YM1, #206 N1); [Kshemkalyani2020Dynamic] rewires (p. 3);
the impossibility (DynLocalImpossible) does not need rewiring: it uses only
edge deletions on the complete footprint K_6.

Capabilities (DYN_CAPS: sensing, hop1): hop1 shows the neighbours' lights
(memory and label), more than [Kshemkalyani2020Dynamic]'s 1-neighbourhood
knowledge (occupancy, IDs, counts; p. 3); the impossibility holds with it, so
the engine statement is stronger than [K] Thm 1 on both counts. It is weaker
only in being the uniform-program reading (one program for every k ≥ 5; [K] is
per k).

Goal: capTask, dispersed and nobody moves again, for every admitted run; it is
hard-coded by composeCap (parts.goal unread) and is stronger than [K] Def. 1
p. 4 (reach a dispersed configuration). The adversary chooses the start and
the graph sequence (p. 3, with the knowledge of the algorithm). IDs [1, k] →
labels {0, …, k-1}, identifier charged (capLabelCharge); synchronous, local
communication. -/
noncomputable def model_dynamic : Model :=
  Assemble.GraphAgents.Compose.composeCap MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.OneInterval.reading parts_dynamic { sensing := true, hop1 := true } true axes_dynamic familyGoal

/-- The team belongs to the instance. -/
theorem model_dynamic_teamAt (u : model_dynamic.Algo) (w : model_dynamic.World) :
    model_dynamic.teamAt u w = model_dynamic.team w := by
  rfl

end MobilityMatters.Survey.Dispersion.Models
