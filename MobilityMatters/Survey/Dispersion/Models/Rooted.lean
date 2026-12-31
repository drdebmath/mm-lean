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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted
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
# The model of the variant `rooted` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Rooted initial configuration" of the family
`dispersion`, as the survey records them: `communication = local`,
`count = k-le-n`, `direction = undirected`, `dynamics = static`,
`faults = none`, `ids = unique`, `initial = rooted`, `timing = sync`. The axes
the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_rooted : GraphAgentAxes where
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
  initial := .rooted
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

/-- The **meanings of the assumptions** of the variant "Rooted initial
configuration" of the family `dispersion`: one value file per assumption the
engine reads, and the goal of the family (the split of the engine by
assumption, `scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_rooted : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Rooted initial configuration" of the family
`dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 213, ruling of 19 Nov 2026): [Augustine2018Tradeoffs] Thm 4 p. 7
(Algorithm 2, Rooted-Graph-LogN, p. 8) and Thm 2 p. 6, [Sudo2024NearLinear]
Thm 1 p. 9, [Kshemkalyani2025Almost] Thm 6.1 p. 19 (full proof, Lemmas 8-9),
[Kshemkalyani2019Efficient] Thm 2.1 p. 5 (proof p. 6).

Graph: arbitrary connected undirected anonymous port-labelled graph, no node
memory: `topology := .arbitrary` (connected), `direction := .undirected`; n is
the number of nodes and m the number of edges. The degree bound D the program
receives stands for the sources' maximum degree ∆ (graph-agent finding "degree
bound D", declared); in the [Sudo2024NearLinear] row min(k, D) ≥ min(k, ∆), so
the row is weaker, and log2 min(k, D) = 0 at k = 1 or D = 1 is absorbed by the
additive constant of `Bound.bigO` (`Framework/Core.lean` l. 73).

Knowledge (GA-known-n): `knowledge := .none`: one uniform program, without n,
m, k; with the adversary's degree bound D. The sources assume more: n and m
([Augustine2018Tradeoffs] §2.1 p. 4, "Robots only know the values of n and m";
Algorithm 2 l. 2 p. 8 counts 2m rounds), a common bound idmax = poly(k) on the
identifiers ([Sudo2024NearLinear] p. 5, used only to store the identifier).
This knowledge is NOT MODELLED: the [Augustine2018Tradeoffs] row is stronger
than its source (kept, not restricted) and is PROVED in the engine without it
(group DFS, `GroupDFSRows.obligation_Augustine2018Tradeoffs_rooted_0_dfs`, for
every k ≤ n, k = n included).

Agents: k ≤ n agents, `count := .kLeN`, with unique identifiers,
`ids := .unique`, drawn from [0, k), the label space `.team`;
[Augustine2018Tradeoffs] uses [1, n^c] (p. 4), [Sudo2024NearLinear] (p. 5) and
[Kshemkalyani2025Almost] (p. 3) draw them from poly(k): declared deviation,
the label space is narrower than the sources', so the upper rows are easier
(no `LABEL_SPACES` entry, as ruled for `base`, hub task 198). The identifier
is charged clog2 k bits in memory unless the program is label-blind
(graph-agent finding "identifier charge"), as [Sudo2024NearLinear] p. 6 counts
log2 idmax; the Ω(log k) memory row holds in the engine by this charge
(`CountedMemoryLower`), not by [Augustine2018Tradeoffs]'s counting argument
(Thm 2 p. 6, all robots on one node, k = n). The entry port is program memory,
so DFS parent and child ports are charged (finding E6), consistent with
O(log(k + ∆)). The note "leaves the smallest-identifier agent at every newly
discovered node" is Algorithm 2 l. 8 p. 8 ("lowest label robot on node").

Communication: local, co-located agents read one another's lights (E4);
[Augustine2018Tradeoffs] p. 7 has the settled robot transmit its parent
pointer to co-located robots (a read). [Kshemkalyani2025Almost] p. 3 lets an
agent write into a co-located agent's memory; the engine has no such write
(graph-agent finding N1), and the [Kshemkalyani2025Almost] row is PROVED
without it (cover DFS, `CoverDFSRows` l. 96). No faults.

Start: all agents on one node, `initial := .rooted`, read as `Graphs.Rooted`
(`Graphs/Agents.lean` l. 265), matching [Augustine2018Tradeoffs] p. 7,
[Sudo2024NearLinear] p. 6 and [Kshemkalyani2025Almost] p. 3; the start delay
(`start := .delay`) is inert under synchronous timing. The time lower bound
([Kshemkalyani2019Efficient] Thm 2.1, a path with all k agents at one end,
proof p. 6) is proved on ring witnesses with all agents on one node, also
rooted instances (`UniformRotorRows`).

Time: synchronous rounds, `timing := .sync`, one Look-Compute-Move per round;
[Sudo2024NearLinear]'s remark that its algorithms work under any fair
scheduler with atomic moves (p. 20) is text only, there is no asynchronous row
on this variant (finding A1).

Goal and time measure: no node hosts two agents and the configuration is
frozen from round t on; the time is the least such t (stabilisation). This is
exactly [Sudo2024NearLinear]'s legitimate configuration (Def. 1 p. 6) and its
time measure. The sources' termination ([Augustine2018Tradeoffs]'s 2m-round
counter; [Sudo2024NearLinear] Appendix A p. 23) is not read (the axis
`termination := .return_` is inert; graph-agent finding "stabilisation vs
termination"); a terminating algorithm stabilises no later than it terminates.

Rows: [Augustine2018Tradeoffs] Thm 4 (stronger than the source, see Knowledge)
and [Kshemkalyani2025Almost] Thm 6.1 are PROVED; [Sudo2024NearLinear] Thm 1 is
FAITHFUL with the declared readings and STATED ONLY; the lower bounds
[Kshemkalyani2019Efficient] Thm 2.1 (Ω(k) time; the survey's "randomized,
unbounded memory, global communication" precondition is a survey synthesis of
the distance argument) and [Augustine2018Tradeoffs] Thm 2 (Ω(log k) memory, by
the identifier charge) are PROVED; the time optimality Θ(k) is PROVED, the
memory optimality (O(log(k + ∆)) against Ω(log k)) is near and has no
declaration; the open question (O(k) time with O(log k) bits) is text only. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_rooted familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_rooted : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_rooted familyGoal false parts_rooted

/-- The team belongs to the instance. -/
theorem model_rooted_teamAt (u : model_rooted.Algo) (w : model_rooted.World) :
    model_rooted.teamAt u w = model_rooted.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
