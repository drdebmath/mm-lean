module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.BoundN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Exploration.Models.Common

@[expose] public section

/-!
# The model of the variant `known_n` of the family `exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Exploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Exploration with stop when $n$ is known" of
the family `exploration`, as the survey records them:
`direction = undirected`, `dynamics = static`, `knowledge = bound-n`,
`termination = stop`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_known_n : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .strongByzantine
  communication := .none
  timing := .async
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .arbitrary
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .boundN
  markers := .none
  marking := .none
  advice := .none
  termination := .stop
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Exploration with stop
when $n$ is known" of the family `exploration`: one value file per assumption
the engine reads, and the goal of the family (the split of the engine by
assumption, `scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_known_n : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.BoundN.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal.meaning

/-- The **model** of the variant "Exploration with stop when $n$ is known" of
the family `exploration`: a lone agent visits every node, and stops, returns,
or keeps going ([Fraigniaud2005Automaton]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Reingold2008Undirected] and [Disser2019Pebbles] and
their Lean reading** (hub task 235, ruling of 20 Nov 2026).

Knowledge (KN-M1, engine finding GA-known-n): `knowledge = bound-n` gives
`knowsBound = true` (`Knowledge/BoundN.lean` l. 28), so the model is
`withBoundFixed` of the composed model (`Compose.lean` l. 367-369,
`composeKnown` ): a world is `(w, N)`, `size (w, N) = N` is the announced
bound, an algorithm is a family `N ↦ A_N`, and `admits` needs the actual size
at most N (`Formalization/BoundedKnowledge.lean` l. 24-45). This is a bound,
not the exact n, which matches both sources: "the agent may depend on n: it
must explore all graphs with at most n nodes" ([Disser2019Pebbles] Cor. 25, p.
33).

Memory (KN-M2, engine finding GA-boundn-bits): under bound-n the memory charge
is the declared state count, `control := fun b _ => b`
(`Knowledge/BoundN.lean` l. 26; `Compose.lean` l. 278-279), and `usedMemory`
(`Compose.lean` l. 261-270), the only place the entry field
`mem.entry : Option (Fin D)` is counted, is dropped. So the entry port is
free, as in the sources ([Disser2019Pebbles] Section 2 reads the entry port as
input), but it is also uncounted writable storage of log2(D+1) bits (finding
E6). Lower bounds whose trap graphs have bounded degree transfer; upper bounds
read a weaker charge than the sources.

Time, termination, agents (KN-M3): one agent, time in epochs
(`EpochTimeBound`, `Compose.lean` l. 252-258); `termination = stop` is read as
`CoversBy ∧ HaltsAt`
(`Assemble/GraphAgents/Assumptions/Family/Exploration/Goal.lean` l. 35-36,
second branch of `T.sel` ), as the sources bound the time to termination (walk
the universal exploration sequence, then stop). Anonymous, `f = 0`,
`timing = async` (A1): inert for one agent. The program receives the
adversary's degree bound D ≥ Δ (finding D-vs-Delta); no row reads Δ. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleKnown axes_known_n familyGoal true` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_known_n : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeKnown axes_known_n familyGoal true parts_known_n

end MobilityMatters.Survey.Exploration.Models
