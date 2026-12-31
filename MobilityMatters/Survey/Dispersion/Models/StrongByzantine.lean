module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine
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
# The model of the variant `strong_byzantine` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Strong Byzantine agents" of the family
`dispersion`, as the survey records them: `communication = local`,
`count = k-le-n`, `direction = undirected`, `dynamics = static`,
`faults = strong-byzantine`, `ids = unique`, `timing = sync`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 1`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_strong_byzantine : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .strongByzantine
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
  -- the label space: Molla2021ByzantineGraphs §1.1 (p. 2): each robot has "a unique identifier
  -- assigned to it from the range [1, n^c], where c > 1" (only the exponent c = 2 is
  -- formalised; the memory charge of the identifier is the engine's `clog2 k`, hub task 215,
  -- as #199 L / #200 M6)
  labelSpace := .powTeam 2

/-- The **meanings of the assumptions** of the variant "Strong Byzantine
agents" of the family `dispersion`: one value file per assumption the engine
reads, and the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_strong_byzantine : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine.meaning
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

/-- The **model** of the variant "Strong Byzantine agents" of the family
`dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Molla2021ByzantineGraphs] (Thm 6, p. 18; model §1.1, pp.
2-3) and [Moses2024Shepherd] (Thm 2.1, p. 6; model p. 2) and their Lean
reading** (hub task 215, ruling of 19 Nov 2026).

Graph: an arbitrary connected, undirected, anonymous graph without node
memory: `topology := .arbitrary`, `direction := .undirected`,
`nodeIds := .anonymous`, `nodeMemory := .none`. Programs receive the
instance's degree bound D (engine finding); neither source gives Δ, the upper
row is unaffected. [Moses2024Shepherd]'s capacitated graphs: uncapacitated k ≤
n is the case c ≡ 1.

Faults (SB): "A strong Byzantine robot has no such restriction on it" (it may
fake its identifier; [Molla2021ByzantineGraphs] §1.1, p. 3;
[Moses2024Shepherd] p. 2, robots that "lie about their IDs"):
`faults := .strongByzantine` (`Faults/StrongByzantine.lean`: the
weak-Byzantine condition without the reported-label clause). A faulty agent
reports one label per round, in the multiset of co-located lights: no Sybil
attack, as [Moses2024Shepherd] p. 2 ("a strong Byzantine robot cannot pretend
to send messages originating from multiple different robots"). F: the
variant's budget f = 1 (engine finding GA-budget, a declared deviation): Thm
6's f ≤ ⌊n/4 − 1⌋ at f = 1 is `1 ≤ size / 4 - 1` (n ≥ 8),
[Moses2024Shepherd]'s f < ⌊(k − 1)/2⌋ is k ≥ 5. G: `goodCount` is free;
harmless at f ≤ 1 (coordinator ruling, as #199/#200 M4). B: a faulty agent's
position at t + 1 is unconstrained (it may jump; GA-byz-move), while the
sources' robots move "to an adjacent node" (p. 3); argued harmless for Thm 6:
both groups trust only sets of at least ⌊n/4⌋ co-located robots, and a jumping
faulty agent is still one agent at one node per round.

Knowledge (K): "Each robot knows the value of n" ([Molla2021ByzantineGraphs]
§1.1, p. 3); "k and n must be known to the shepherd" ([Moses2024Shepherd] Thm
2.1). The model has `knowledge := .none`, and `composeTCounted` never reads
`knowsBound` (GA-known-n). On the rooted k = n starts of the Thm 6 row, every
agent reads n at round 0 as the size of the co-located multiset
(`collapseView`, `Core.lean`; faulty agents included) and stores it in its
register: argued, not compiled.

Agents: "a unique identifier assigned to it from the range [1, n^c], where c >
1" ([Molla2021ByzantineGraphs] §1.1, p. 2): `ids := .unique`,
`labelSpace := .powTeam 2` (L; only c = 2 is formalised); the identifier is
charged in memory as `clog2 k` by `composeTCounted` (identifier charge, engine
finding). k = n is the instance predicate of the Thm 6 row (`team = size`);
the axis is `count := .kLeN`. Memory: registers are ℕ, so the unbounded memory
of the sources' maps is available ([Moses2024Shepherd] p. 2: "all robots have
unlimited memory").

Shepherd: [Moses2024Shepherd] p. 2, "one of them is designated the shepherd.
This robot can never be Byzantine. All robots can detect if a co-located robot
is the shepherd". The model has no distinguished agent (`help := .none`; the
program is uniform, `GraphUniformView`; labels are forgeable; the fault set is
any set of at most one agent): engine finding GA-shepherd. The
[Moses2024Shepherd] row is NOT STATED.

Time and communication: synchronous rounds: `timing := .sync`; the start delay
(`start := .delay`) is inert under synchronous timing. Co-located robots
exchange messages: `communication := .local`. S: group B moves "only when they
get an instruction from a set of at least ⌊n/4⌋ robots from group A"
([Molla2021ByzantineGraphs] §4, pp. 17-18); the engine reads the instruction
from the lights one round later (E3 / GA-follow), a constant factor; no effect
on O(n^3). The view is richer than the sources' (E2/E4): upper rows
unaffected. Start: `initial := .arbitrary`; the Thm 6 row is restricted to the
rooted starts (`instances`, "when all robots start in a gathered
configuration", p. 18).

Goal: each node has at most one non-Byzantine robot and the robots
"subsequently terminate" ([Molla2021ByzantineGraphs] Def, p. 3): the family's
goal is stabilisation (the good agents dispersed from some round on), not
termination; `termination := .return_` is inert (engine finding).

Rows: the [Molla2021ByzantineGraphs] Thm 6 row is stated over the rooted
starts with k = n and n ≥ 8, time O(n^3); the [Moses2024Shepherd] row is NOT
STATED (GA-shepherd, GA-known-n); the lower bound Ω(k) time
([Kshemkalyani2019Efficient] Thm 2.1) stays stated for every k; it is
non-vacuous only once the model has a solver. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_strong_byzantine familyGoal` of the
-- old engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_strong_byzantine : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_strong_byzantine familyGoal false parts_strong_byzantine

/-- The team belongs to the instance. -/
theorem model_strong_byzantine_teamAt (u : model_strong_byzantine.Algo) (w : model_strong_byzantine.World) :
    model_strong_byzantine.teamAt u w = model_strong_byzantine.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
