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
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Dispersion.Models.Common

@[expose] public section

/-!
# The model of the variant `base` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Arbitrary graph, arbitrary initial
configuration" of the family `dispersion`, as the survey records them:
`communication = local`, `count = k-le-n`, `direction = undirected`,
`dynamics = static`, `faults = none`, `ids = unique`, `timing = sync`. The
axes the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_base : GraphAgentAxes where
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

/-- The **meanings of the assumptions** of the variant "Arbitrary graph,
arbitrary initial configuration" of the family `dispersion`: one value file
per assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_base : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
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

/-- The **model** of the variant "Arbitrary graph, arbitrary initial
configuration" of the family `dispersion`: the agents disperse: no node hosts
two of them ([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 198, ruling of 19 Nov 2026): [Augustine2018Tradeoffs] Thm 5 p. 9,
[Kshemkalyani2019Efficient] (arXiv 1805.12242v1) Thm 3.1 p. 8,
[Kshemkalyani2019Fast] Thm 1.1 p. 3, [Shintaku2020Knowledge] Thm 1 p. 11,
[Kshemkalyani2021NearOptimal] Thm 1.1 p. 2, [Sudo2024NearLinear] Thm 2 p. 13,
[Kshemkalyani2025Almost] Thm 8.1 p. 21 (proof sketched).

Graph: arbitrary connected undirected anonymous port-labelled graph, no node
memory: `topology := .arbitrary` (connected), `direction := .undirected`; n is
the number of nodes and m the number of edges. The degree bound D the program
receives stands for the sources' maximum degree ∆ (graph-agent finding "degree
bound D", declared). The memory rows in log n stay meaningful although D is
not bounded by n: the used memory counts the reached (state, data, entry port)
values, and an entry port is below the real degree.

Knowledge: `knowledge := .none`: one uniform program, without n, m, k or ∆.
The sources assume more: n and m ([Augustine2018Tradeoffs] §2.1 p. 4, "Robots
only know the values of n and m"), k ([Kshemkalyani2019Efficient] p. 5, "We
assume each robot knows k"), m, ∆ and k ([Kshemkalyani2019Fast] p. 2), a
common bound idmax = poly(k) on the identifiers ([Shintaku2020Knowledge] p. 3,
[Sudo2024NearLinear] p. 5). This knowledge is NOT MODELLED: those rows are
stronger than their sources (kept, not restricted) and are proved in the
engine without it (Asvl, ID-DFS walker).

Agents: k ≤ n agents, `count := .kLeN`, with unique identifiers,
`ids := .unique`, drawn from [0, k), the label space `.team`;
[Augustine2018Tradeoffs], [Kshemkalyani2019Efficient], [Kshemkalyani2019Fast]
and [Kshemkalyani2021NearOptimal] use [1, k] (or [1, n^c]);
[Shintaku2020Knowledge], [Sudo2024NearLinear] and [Kshemkalyani2025Almost]
draw the identifiers from poly(k): declared deviation, the label space is
narrower than the source's, so the upper rows are easier. The identifier is
charged clog2 k bits in memory unless the program is label-blind (graph-agent
finding "identifier charge"); the Ω(log k) memory lower bound holds in the
engine by this charge, proof `CountedMemoryLower`, and not by
[Augustine2018Tradeoffs]'s counting argument (Thm 2 p. 6). The entry port is
program memory, so DFS parent and child ports are charged (finding E6),
consistent with O(log(k + ∆)).

Co-located agents read and write one another's memory (graph-agent finding
N1): the sources' settled robots keep information for visitors
([Kshemkalyani2019Efficient] pp. 6-7; [Kshemkalyani2021NearOptimal] p. 4;
[Kshemkalyani2025Almost] p. 3).

Start: arbitrary initial configuration, `initial := .arbitrary`, which admits
rooted starts; the start delay (`start := .delay`) is inert under synchronous
timing.

Time: synchronous rounds, `timing := .sync`, one Look-Compute-Move per round;
the asynchronous remarks of the sources ("holds in the asynchronous model
too", [Kshemkalyani2021NearOptimal] Thm 1.2 p. 2) are text only, there is no
asynchronous row on this variant (finding A1). No faults.

Goal and time measure: no node hosts two agents and the configuration is
frozen from round t on; the time is the least such t (stabilisation). The
sources' local termination is not read (the axis `termination := .return_` is
inert; graph-agent finding "stabilisation vs termination"); a terminating
algorithm stabilises no later than it terminates. The three open questions of
the variant are text only (generator-wide `True` convention, planned hub task
347). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_base familyGoal` of the old engine,
-- by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_base : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_base familyGoal false parts_base

/-- The team belongs to the instance. -/
theorem model_base_teamAt (u : model_base.Algo) (w : model_base.World) :
    model_base.teamAt u w = model_base.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
