module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Exploration.Models.Common

@[expose] public section

/-!
# The model of the variant `dynamic_labelled` of the family `exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Exploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "$T$-interval-connected graphs, labelled
nodes" of the family `exploration`, as the survey records them:
`direction = undirected`, `dynamics = 1-interval`, `node-ids = labelled`,
`termination = stop`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_dynamic_labelled : GraphAgentAxes where
  dynamics := .oneInterval
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .strongByzantine
  communication := .none
  timing := .async
  nodeMemory := .none
  nodeIds := .labelled
  topology := .arbitrary
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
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

/-- The **meanings of the assumptions** of the variant "$T$-interval-connected
graphs, labelled nodes" of the family `exploration`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_dynamic_labelled : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal.meaning

/-- The **model** of the variant "$T$-interval-connected graphs, labelled
nodes" of the family `exploration`: a lone agent visits every node, and stops,
returns, or keeps going ([Fraigniaud2005Automaton]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Sudo2026Tight] and their Lean reading** (hub task 234,
ruling of 20 Nov 2026; arXiv v2, papers/Sudo2026Tight.arxiv-v2.pdf, PDF
pages). The model is KEPT, but its two result rows and the lower bounds 0 and
2 are NOT STATED (`RESULT_NOT_STATED`); the window lower bound (Thm 3) was
already not stated.

Graph (DL-M1, engine finding GA-static-dynamics): the source explores a
dynamic graph G_t = (V, E(t)) with E(t) ⊆ E, T-interval connected ("(V, ⋂_{i ∈
[t..t+T−1]} E(i)) is connected for all t", Section 1.2 p. 4), the agent
crossing only the present ports P(ν(t), t). The survey's axes say
`dynamics = 1-interval`, but `Assemble/GraphAgents/Compose.lean` never reads
the axis (readings l. 282-293), so the agent walks a FIXED graph. The model
has no T and no E(t), and `Model` measures only size, edges, team and degree,
so neither the window hypothesis T ≥ τ(n, m) nor a window row can be stated.
An arbitrary-graph dynamic exploration builder is planned (depending on hub
task 234; `Assemble.DynamicRing` and hub task 394 are ring-only).

View (DL-M2): KT0 gives "(id(ν(t)), P(ν(t), t), p_in(t))" (p. 4), with no
degree (v1 gave δ(ν(t)); v2 learns only the largest port number seen). The
engine shows the node's own label (`NodeIds.Labelled`), its degree, the entry
port and the reverse port of every incident edge (finding E4): richer than
KT0. KT1 adds "the identifiers of all neighbors of ν(t) in G_t together with
the corresponding port numbers" (p. 4); the engine has no neighbour
identifiers (engine finding GA-nbr-ids), so the KT1 rows (Thms 2, 5) have no
model.

Instances (DL-M3): the source assumes m ≥ n (Note 1 p. 5: with m = n − 1
"every edge must be present at all times" and the problem is static), Thms 1-5
for n ≥ 3 and every m ∈ [n..C(n,2)]. The model admits every connected labelled
graph (`Topology.Arbitrary`, `GraphSize.Countable` ), trees included, so the Ω
lower rows (`NeedsOmegaTime`, some instance of every size) held trivially on
paths.

Agent, axes (DL-M4): one deterministic agent with unbounded memory (the
algorithms keep a map); `timing = async` (fair SSYNC, finding A1),
`faults = strong-byzantine` with `f = 0` and `start = delay` are inert for one
agent (one-agent axes finding, hub task 124). Termination `stop`: the KT0
agent "may choose to terminate" (p. 4).

Goal and time (DL-M5): `termination = stop` is read as
`CoversBy walk t ∧ HaltsAt walk t`
(`Assemble/GraphAgents/Assumptions/Family/Exploration/Goal.lean`, second
branch of `T.sel` ): visit every node and stop, as in the source. Time is
rounds; the source omits the stay option (footnote 1 p. 4: "If the agent
waits, the adversary may repeat the current snapshot"), so its time counts
moves; staying in Lean only adds rounds, faithful for upper rows. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assemble axes_dynamic_labelled familyGoal true` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_dynamic_labelled : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_dynamic_labelled familyGoal true parts_dynamic_labelled

end MobilityMatters.Survey.Exploration.Models
