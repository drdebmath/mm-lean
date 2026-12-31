module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.Crash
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
# The model of the variant `crash` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Crash faults" of the family `dispersion`, as
the survey records them: `communication = local`, `count = k-le-n`,
`direction = undirected`, `dynamics = static`, `faults = crash`,
`ids = unique`, `timing = sync`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 1`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_crash : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .crash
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
  crashes := 1
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Crash faults" of the
family `dispersion`: one value file per assumption the engine reads, and the
goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_crash : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.Crash.meaning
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

/-- The **model** of the variant "Crash faults" of the family `dispersion`:
the agents disperse: no node hosts two of them ([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 202, ruling of 19 Nov 2026): [Pattanayak2021Tolerating] pp. 1-3, Thm 1.1
p. 2, Lemma 4.2 p. 6; [Chand2023FaultTolerant] pp. 5-8, Thm 5.6 p. 7, Alg. 1
p. 10, Lemma 5.5; [Pattanayak2023Spite] (abstract only; the PDF is not in
papers/: theorem, page and ID range pending); [Kshemkalyani2019Efficient] Thm
2.1 p. 5; [Augustine2018Tradeoffs] Thm 2 p. 6.

Crashes (graph-agent finding GA-crash-vis): a crashed agent stays at its node,
visible, with its light and memory frozen (`Common/Faults.lean` l. 33-37); the
sources' crashed robots vanish ([Chand2023FaultTolerant] p. 5, "not visible or
sensible to other robots"; [Pattanayak2021Tolerating] p. 3). Upper rows
transfer with a heartbeat: realised in the Lean proof of the Spite row
(`IDDFSRun.probe_res`, parity heartbeat); for [Pattanayak2021Tolerating] and
[Chand2023FaultTolerant] the transfer is argued at O(1) extra bits and rounds,
not Lean-checked. Lower bounds proved in the engine are stronger than the
sources'.

Fault budget (graph-agent finding GA-budget): `crashes := 1` per variant; the
sources allow f ≤ k crashes, unknown to the robots ([Pattanayak2021Tolerating]
p. 3, [Chand2023FaultTolerant] p. 5). Every row is stated at f = 1, which is
weaker than the sources (declared). The faulty set is the non-good agents of
the instance (goodCount free: harmless, indices interchangeable; goodCount =
team is admitted for the lower rows); the crash time is chosen per execution,
at a round boundary.

Start: `initial := .arbitrary`. The rows of [Pattanayak2021Tolerating] and
[Chand2023FaultTolerant] are restricted to the rooted starts (INSTANCE_CLASS,
hub task 202 G1): [Pattanayak2021Tolerating] p. 3, "we only consider rooted
Cinit"; [Chand2023FaultTolerant] Thm 5.6. The Spite row is for arbitrary
starts.

Knowledge: `knowledge := .none`; the program reads the degree bound D ≥ Δ
(finding "degree bound D"). C_1: k is not given to the program (declared
deviation): [Chand2023FaultTolerant] Alg. 1 (p. 10, "Require: ... k is the
number of robots") uses k only in the 7k² termination loop (l. 2, Lemma 5.5);
the waits 3i, 2i use the rank, which the labels [0, k) give; argued, not
checked. A proof of the row must not assume k.

Agents: unique identifiers, labels in [0, k) (`labelSpace` default `.team` ),
the [1, k] of [Pattanayak2021Tolerating] p. 2 and [Chand2023FaultTolerant] p.
8; charged clog2 k (finding "identifier charge"): the Ω(log k) memory row
holds by this charge, not by [Augustine2018Tradeoffs]'s counting argument
(stated there for k = n).

Communication local, synchronous rounds, one Look per round, no sub-rounds
(E3). The start delay is inert under sync (execDelay 0) and
`termination := .return_` is inert. Goal: stabilisation (good agents dispersed
and frozen); [Pattanayak2021Tolerating] Def. 2.1 p. 3 is exactly this,
[Chand2023FaultTolerant] Def. 1 p. 6 also asks for termination (the row is
weaker). The open questions are text only. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_crash familyGoal` of the old engine,
-- by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_crash : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_crash familyGoal false parts_crash

/-- The team belongs to the instance. -/
theorem model_crash_teamAt (u : model_crash.Algo) (w : model_crash.World) :
    model_crash.teamAt u w = model_crash.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
