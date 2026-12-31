module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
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
# The model of the variant `ring` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Rings and paths" of the family `dispersion`,
as the survey records them: `communication = local`, `count = k-le-n`,
`direction = undirected`, `dynamics = static`, `faults = none`,
`ids = unique`, `timing = sync`, `topology = ring`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_ring : GraphAgentAxes where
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

/-- The **meanings of the assumptions** of the variant "Rings and paths" of
the family `dispersion`: one value file per assumption the engine reads, and
the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_ring : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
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

/-- The **model** of the variant "Rings and paths" of the family `dispersion`:
the agents disperse: no node hosts two of them ([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 212, ruling of 19 Nov 2026): [Augustine2018Tradeoffs] (arXiv
1707.05629v4) §2.1 p. 4, §3.1 p. 5, Thm 2 p. 6, Thm 3 p. 7;
[Kshemkalyani2019Efficient] (arXiv 1805.12242v1) §2 p. 5, Thm 2.1;
[Kshemkalyani2025Almost] Thm 8.1 p. 21 (proof sketched); [Molla2019Randomness]
Thm 2 p. 9, §3.2 p. 8, Open Problem 1 p. 18 (the open row).

Graph: rings only, `topology := .ring` (`Graphs.IsRing` = connected and
2-regular: cycles, n ≥ 3), undirected, anonymous nodes, adversarial ports, no
node memory. The survey titles the variant "Rings and paths" and
[Augustine2018Tradeoffs] Thm 3 p. 7 covers paths, rings and trees: paths are
NOT admitted here (declared deviation, ruling #212 (1)); paths are trees and
are covered by the variant `tree`, which states the same rows.

Knowledge: `knowledge := .none`. [Augustine2018Tradeoffs] §2.1 p. 4 gives the
robots n and m and uses n only for the 2n-round counter of its termination
(Alg. 1 p. 7): NOT MODELLED; the row of Thm 3 is stronger than its source
(kept) and is proved without it (tour walker). The degree bound the program
receives stands for ∆ = 2 (graph-agent finding "degree bound D"); no ring row
reads it.

Agents: k ≤ n, `count := .kLeN`, identifiers in [0, k), the label space
`.team`, charged clog2 k bits unless the program is label-blind (graph-agent
finding "identifier charge"). [Kshemkalyani2019Efficient] p. 5 draws the
identifiers from [1, k] (exact); [Augustine2018Tradeoffs] §2.1 p. 4 writes [1,
c log n] (apparently a typo, as in hub task 201); [Kshemkalyani2025Almost] p.
3 draws them from [1, k^O(1)]: the label space is narrower than that source's,
so the upper rows are easier (as for `base`, hub task 198). Co-located agents
communicate, one exchange per round (finding E3).

Start and time: arbitrary initial configuration (admits rooted starts; k = n
is the instance predicate of the [Augustine2018Tradeoffs] row); synchronous
rounds, the start delay inert. The time is the stabilisation time (dispersed
and frozen), not the sources' termination; the termination axis `.return_` is
inert (finding "stabilisation vs termination"). No faults.

Memory: counted (`composeTCounted`): ⌈log₂⌉ of the used (state, data, entry)
values, the registers and the identifier charge; [Augustine2018Tradeoffs] §2.1
p. 4 counts every bit a robot stores. The tour walker uses at most 3 bits
besides the identifier, so both halves of the Θ(log k) memory row are the
identifier charge: the Ω(log k) row holds by the identifier charge
(`CountedMemoryLower`), not by [Augustine2018Tradeoffs] Thm 2's pigeonhole
argument, which is stated for k = n.

The Ω(k) time row holds on rings by [Augustine2018Tradeoffs] §3.1 p. 5 (rooted
ring, the farthest target about k/2 away); [Kshemkalyani2019Efficient] Thm
2.1's witness is a line graph (a path; the variant tree).

The open question concerns randomized anonymous agents with termination
([Molla2019Randomness]); the engine has no random source (#196 E1) and no
terminated status: text only; its move to `anonymous-randomized` is in the
coordinator's survey-data batch. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_ring familyGoal` of the old engine,
-- by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_ring : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_ring familyGoal false parts_ring

/-- The team belongs to the instance. -/
theorem model_ring_teamAt (u : model_ring.Algo) (w : model_ring.World) :
    model_ring.teamAt u w = model_ring.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
