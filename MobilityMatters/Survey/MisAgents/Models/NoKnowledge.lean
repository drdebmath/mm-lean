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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MisAgents.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MisAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `no_knowledge` of the family `mis-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MisAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "No knowledge" of the family `mis-agents`, as
the survey records them: `communication = local`, `direction = undirected`,
`dynamics = static`, `ids = unique`, `timing = sync`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 0`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
def axes_no_knowledge : GraphAgentAxes where
  dynamics := .static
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
  -- the label space: Pattanayak2024MIS §2 (PDF p. 4): "All agents have unique IDs taken from
  -- the range [1, n^c], for some constant c"; Kshemkalyani2024AgentLE p. 3: [1, n^O(1)];
  -- Kaur2026MIS p. 4: [1, n^c] (counted; the sources allow any constant c, only c = 2 is
  -- formalised)
  labelSpace := .powTeam 2

/-- The **meanings of the assumptions** of the variant "No knowledge" of the
family `mis-agents`: one value file per assumption the engine reads, and the
goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_no_knowledge : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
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
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MisAgents.Goal.meaning

/-- The **model** of the variant "No knowledge" of the family `mis-agents`:
the agents settle on the nodes of a maximal independent set
([Kshemkalyani2024AgentLE]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Audit of hub task 125 (17 Nov 2026): the assumptions of [Pattanayak2024MIS],
[Kshemkalyani2024AgentLE] and [Kaur2026MIS] and their Lean reading.**

NOT FAITHFUL: the programs receive the degree bound D of the instance (D ≥ Δ,
adversarial), and the rows read D, not Δ (D4); the sources give the agents no
graph parameter ([Kshemkalyani2024AgentLE] p. 3, [Kaur2026MIS] Thm 1 p. 28).

Identifiers: unique, in [1, n^c]; only c = 2 is formalised (`labelSpace :=
.powTeam 2`, D3).

Start = delay has no effect under sync (D6). The MIS result of
[Kshemkalyani2024AgentLE] is Theorem 20, §5, PDF p. 22 (D7). The goal is read
in a round (`Survey.MisAgents.GoalAt`, D1/D2).

known-n-delta: no model; the engine does not give n and Δ to the program (D5).

**Audit of hub task 281 (23 Nov 2026).** Time is stabilisation: the first
round from which `GoalAt` holds for good; the sources bound termination
([Pattanayak2024MIS] p. 4, [Kaur2026MIS] p. 4, [Kshemkalyani2024AgentLE] p.
3), so the upper rows are weaker than the papers and implied by them.

Memory includes the identifier charge clog2(k + k^2) and the entry port
(engine finding E6), O(log n) bits. ENGINE ARTEFACT: by this charge alone
every algorithm uses Ω(log n) bits; that is a property of the engine's memory
measure, not a proof of the sources' memory lower bound ([Pattanayak2024MIS]
p. 4 calls O(log n) bits optimal because an agent stores its ID).

[Kshemkalyani2024AgentLE] lets an agent write into a co-located agent (§1.2):
constant-factor deviation (finding N1). The rooted row of [Pattanayak2024MIS]
is Theorem 3.1, PDF p. 5 (Algorithm MIS-GraphRooted, no knowledge).

known-n-delta: the results of [Pattanayak2024MIS] (Thms 3.4, 3.5) and
[Kshemkalyani2026Leader] (Thm 3) are not stated (`RESULT_NOT_STATED`, hub task
281). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTSpace axes_no_knowledge familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_no_knowledge : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTSpace axes_no_knowledge familyGoal false parts_no_knowledge

/-- The team belongs to the instance. -/
theorem model_no_knowledge_teamAt (u : model_no_knowledge.Algo) (w : model_no_knowledge.World) :
    model_no_knowledge.teamAt u w = model_no_knowledge.team w := by
  rfl

end MobilityMatters.Survey.MisAgents.Models
