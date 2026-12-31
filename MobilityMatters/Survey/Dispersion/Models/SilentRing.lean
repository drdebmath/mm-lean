module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Ring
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
# The model of the variant `silent_ring` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Silent agents on rings" of the family
`dispersion`, as the survey records them: `communication = none`,
`count = k-le-n`, `direction = undirected`, `dynamics = static`,
`faults = none`, `ids = unique`, `timing = sync`, `topology = ring`. The axes
the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_silent_ring : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .ring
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

/-- The **meanings of the assumptions** of the variant "Silent agents on
rings" of the family `dispersion`: one value file per assumption the engine
reads, and the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_silent_ring : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Ring.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Silent agents on rings" of the family
`dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 214, ruling of 19 Nov 2026; PDF pages): [Das2025SilentRing] (arXiv
2408.05491v1) §2 pp. 2-3 (model), Thm 14 p. 22 (upper), Lemma 15 and Thm 16 p.
23 (time lower), §4 p. 24; [Gorain2022Silent] Thm 2.3 pp. 33-34 (memory lower,
on the 2-node graph).

Graph: a ring (`topology := .ring`, `Graphs.IsRing` ), undirected, anonymous
nodes, no node memory. Ports adversarial (graph-agent finding GA-ports: the
orientation axis is not read), while [Das2025SilentRing] §2 p. 2 assumes "The
ring is oriented ... the labeling of the ports has the same orientation": the
model's ring is unoriented.

Knowledge: `knowledge := .none`; [Das2025SilentRing] p. 3 assumes "L is known
to all the robots": not modelled (GA-known-n; no value gives L).

Start: `initial := .arbitrary`, as [Das2025SilentRing] (arbitrary multi-source
starts, p. 2): faithful.

Sensing (graph-agent finding GA-silent-count): `communication := .none`,
admissible programs are `Silent` (`Assemble/GraphAgents/Core.lean` l.
1621-1622: they ignore the co-located lights); the view still carries the
exact number of agents at the node every round (`Core.lean` l. 1251-1253,
`card {a | pos a = pos i}` ). The sources give less: [Gorain2022Silent] §1.3
p. 3, a robot learns whether it is alone and whether the number of robots at
its node increased or decreased; [Das2025SilentRing] §2 p. 3, the robots "can
not identify the exact number". Declared deviation: the upper rows are easier
(the flags are derived from the count by storing the previous count, O(log k)
bits); the lower-bound arguments use only that two co-located robots in equal
states observe the same events, which holds with counts too (argued). The
weaker-sensing open questions are not statable.

Agents and identifiers (graph-agent finding GA-labelspace-default): k ≤ n
agents (`count := .kLeN`), unique identifiers drawn from [0, k) (no
`LABEL_SPACES` entry, `.team` ), charged clog2 k bits unless the program is
label-blind (finding "identifier charge"). The sources draw them from [0, L]
with k − 1 ≤ L ([Gorain2022Silent] p. 3) or L ≥ k ([Das2025SilentRing] p. 3),
L arbitrary; the model has L = k − 1 only, and `Model.labelSpace` and
`Model.startDistance` are the junk default 0
(`Formalization/Framework/Core.lean` l. 279, 286; `composeTCounted` does not
set them). So every Ω(log L) row is NOT STATED over this model (the #44
previews over `Survey/Dispersion/SilentLabelled.lean` stay the intended
statements, planned follow-up), and an upper row in L is read with L = k − 1
(narrower label space, the row is easier).

Time: synchronous rounds (`timing := .sync`); the start delay (`start :=
.delay`) is inert under synchronous timing, so agents that wake up at
different times are not modelled. No faults. Memory counted
(`composeTCounted`); the entry port is program memory, so the parent and child
ports of [Gorain2022Silent]'s DFS (p. 33) are charged, consistent with its
O(log ∆) (finding E6). No port-access axiom: a program outputs any port of Fin
D (`Core.lean` l. 1613), so [Molla2019Randomness]'s Ω(log ∆) (§2 p. 6, cited
by [Gorain2022Silent] p. 33) does not transfer (finding E5); the degree bound
D the program receives stands for ∆ (finding "degree bound D").

Goal and time measure: no node hosts two agents and the configuration is
frozen from round t on (`Specs.Disperses`), the time is the least such t
(stabilisation). [Gorain2022Silent] Thm 2.2 p. 33 states termination ("The
algorithm terminates"), [Das2025SilentRing] Thm 14 p. 22 bounds dispersion;
the termination axis `.return_` is inert (finding "stabilisation vs
termination"); a terminating algorithm stabilises no later than it terminates.

Rows: [Das2025SilentRing] Thm 14 NOT STATED (GA-ports and no known L: over
this model it would be the survey's open question
`open_silent_ring_dispersion_0`, "Unoriented rings"), and so the two tightness
rows; the time lower bound Ω(k + log L) NOT STATED (GA-labelspace-default);
the memory lower bound Ω(log L) is report-only (#44 Q2: [Gorain2022Silent] Thm
2.3 is on the 2-node graph, transferred by argument); the open question is
text only. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_silent_ring familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_silent_ring : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_silent_ring familyGoal false parts_silent_ring

/-- The team belongs to the instance. -/
theorem model_silent_ring_teamAt (u : model_silent_ring.Algo) (w : model_silent_ring.World) :
    model_silent_ring.teamAt u w = model_silent_ring.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
