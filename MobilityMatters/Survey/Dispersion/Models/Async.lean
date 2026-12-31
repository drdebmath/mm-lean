module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async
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
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Dispersion.Models.Common

@[expose] public section

/-!
# The model of the variant `async` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Asynchronous agents" of the family
`dispersion`, as the survey records them: `communication = local`,
`count = k-le-n`, `direction = undirected`, `dynamics = static`,
`faults = none`, `ids = unique`, `timing = async`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_async : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .local
  timing := .async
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

/-- The **meanings of the assumptions** of the variant "Asynchronous agents"
of the family `dispersion`: one value file per assumption the engine reads,
and the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_async : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async.meaning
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

/-- The **model** of the variant "Asynchronous agents" of the family
`dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Kshemkalyani2019Efficient] / [Kshemkalyani2025AsyncTCS],
[Kshemkalyani2021NearOptimal], [Kshemkalyani2025Almost] and
[Pattanayak2025OptimalAsync], and their Lean reading** (hub task 197,
coordinator ruling of 19 Nov 2026).

Asynchrony (graph-agent finding A1, hub task 197): `timing := .async` reads a
fair round schedule (`Timing/Async.lean` l. 26, `σ.Fair`;
`Common/Schedule.lean` l. 19-22: every agent is activated in infinitely many
rounds), with one atomic Look-Compute-Move per activation
(`Graphs/AgentsRound.lean`): agents are never on an edge and views are never
stale, so the engine's async is fair SSYNC. The sources' ASYNC is wider
([Kshemkalyani2021NearOptimal] p. 4, [Kshemkalyani2025Almost] p. 3: "no
assumption is made on the number and frequency of CCM cycles";
[Kshemkalyani2019Efficient] pp. 4-5, [Kshemkalyani2025AsyncTCS] p. 3: "each
robot executes its steps at an independent pace"). SSYNC runs are ASYNC runs,
so (i) the sources' ASYNC upper bounds imply the rows, but an upper bound
PROVED in this model certifies fair SSYNC only; (ii) a lower bound or
impossibility PROVED in this model implies the ASYNC one, while a source's
ASYNC lower bound transfers only if its adversary is atomic (the two
lower-bound rows here use the FSYNC schedule, which is fair: `epochsBy_fsync`,
`Core.lean` l. 1554).

Time: epochs (`composeTCounted ... true`; `Parts.EpochTimeBound`,
`Compose.lean` l. 252; `EpochsBy`, `Core.lean` l. 1549: an epoch ends once
every agent has been activated since the previous one), the sources' epoch
([Kshemkalyani2021NearOptimal] p. 4: "the smallest interval of time within
which each robot is guaranteed to be active at least once";
[Kshemkalyani2025Almost] p. 3, [Pattanayak2025OptimalAsync] pp. 6-7).
[Kshemkalyani2019Efficient] and [Kshemkalyani2025AsyncTCS] count each robot's
own steps; an epoch gives every robot at least one step, so S steps are at
most S epochs.

Clock: [Kshemkalyani2019Efficient] p. 5 and [Kshemkalyani2025AsyncTCS] p. 3
give the robots "a real-time synchronized clock" to order arrivals on
single-lane edges; the engine has no clock and no real-time order of arrivals.
Their algorithms are read with ties broken by label (argued, not
Lean-checked).

Graph and knowledge: any connected undirected port-labelled graph,
`topology := .arbitrary`; `knowledge := .none` (`Knowledge.nothing`): the
program knows none of n, m, k, Δ ([Kshemkalyani2021NearOptimal],
[Kshemkalyani2025Almost], [Pattanayak2025OptimalAsync];
[Kshemkalyani2025AsyncTCS] p. 3: "The robots also need not know k";
[Kshemkalyani2019Efficient] p. 5 assumes k known, so its row is read through
[Kshemkalyani2025AsyncTCS] Thm 5.1, p. 6). The program reads the instance's
degree bound D (D ≥ Δ) and the rows read D for Δ (graph-agent finding "degree
bound D"; declared deviation). m is the number of edges (`instanceEdges`,
`Core.lean` l. 1530).

Agents: unique identifiers, `labelSpace := .team`: labels in [0, k)
(`LabelSpaceOk`, `Core.lean` l. 1379), the range [1, k] of
[Kshemkalyani2019Efficient] p. 5 and [Kshemkalyani2025AsyncTCS] p. 3.
[Kshemkalyani2025Almost] p. 3 and [Pattanayak2025OptimalAsync] p. 6 draw
identifiers from [1, k^O(1)]; their rows are read over the smaller class [0,
k) (weaker, implied by the sources). Every program that reads labels is
charged `labelCharge` = ⌈log₂ k⌉ bits (`Core.lean` l. 1671; graph-agent
finding "identifier charge"), so the Ω(log k) memory row holds by the stored
identifier, not by [Augustine2018Tradeoffs] Thm 2's counting argument. Team: k
≤ n agents (`count := .kLeN`).

Co-located writes: [Kshemkalyani2021NearOptimal] p. 4,
[Kshemkalyani2025Almost] p. 3 and [Pattanayak2025OptimalAsync] p. 6 let a
departing agent write into the memory of an agent staying at the node; the
engine shows only the pre-compute light of co-located agents (graph-agent
finding N1, hub task 271): declared constant-factor deviation, argued, not
Lean-checked.

Start, termination and goal: `initial := .arbitrary` (every source treats
arbitrary starts; [Pattanayak2025OptimalAsync] proves the rooted start, Thm 2
p. 19, and only sketches the arbitrary one, §6 p. 20); `start := .delay` is
inert under a fair schedule (a late agent is an unscheduled one);
`termination := .return_` is inert for dispersion. The goal
(`Family/Dispersion/Goal.lean` l. 31-37) is dispersion that stays from some
round on: the time measured is stabilisation, not termination (graph-agent
finding on stabilisation); the sources' docked or settled agents stay
([Kshemkalyani2025AsyncTCS] p. 2: they "remain active").

Open questions: whether semi-synchronous schedulers are separated from ASYNC
cannot be stated in this model, whose async is fair SSYNC (A1); both open
questions of the variant are NOT STATED text records (`OPEN_NOT_STATED` of
`scripts/formalize.py`, hub task 197). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_async familyGoal true` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_async : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_async familyGoal true parts_async

/-- The team belongs to the instance. -/
theorem model_async_teamAt (u : model_async.Algo) (w : model_async.World) :
    model_async.teamAt u w = model_async.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
