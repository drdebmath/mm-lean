module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global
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
# The model of the variant `global` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Global communication" of the family
`dispersion`, as the survey records them: `communication = global`,
`count = k-le-n`, `direction = undirected`, `dynamics = static`,
`faults = none`, `ids = unique`, `timing = sync`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_global : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .global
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

/-- The **meanings of the assumptions** of the variant "Global communication"
of the family `dispersion`: one value file per assumption the engine reads,
and the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_global : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global.meaning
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

/-- The **model** of the variant "Global communication" of the family
`dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 208, ruling of 19 Nov 2026): [Kshemkalyani2022GlobalJ] (JPDC 161) pp. 2,
4-6, 11, 17 (Thms 1.1, 2.1, 2.3); [Kshemkalyani2025Almost] (arXiv preprint)
pp. 2-3, Thm 8.1 p. 21 (proof sketched); [Kshemkalyani2021NearOptimal] Thm 1.1
p. 2.

Communication (graph-agent finding GA-global, fixed by hub task 362, 26 Nov
2026): `communication := .global` is read with the global view.
`Communication/Global.lean` sets `glob := true`, and the static builders' runs
then follow `graphAgentSystemG true` (`Compose.Parts.execOk`, `Parts.usedRegs`
), whose view holds the lights of every other agent, wherever it is
(`graphAgentSystemG_look_others_global`); positions are not given. The dynamic
engine `composeDyn` is not routed (no global variant uses it). Source:
[Kshemkalyani2022GlobalJ] p. 4: "a robot is capable to communicate with any
other robot in the system, irrespective of their positions". Before #362 the
variant was read as local: the proof of `lb_global_0` over the co-located run
(`UniformRotorRows`) was withdrawn (STATED ONLY), and `lb_global_1`
(`GlobalMemoryLower`) was re-checked over the global view
(`GlobalLabelSymmetry.full_admitted` with `sym_run` ); it stays PROVED.

Rows: `global_0` ([Kshemkalyani2022GlobalJ] Thm 1.1(a), O(kΔ) rounds,
O(log(k+Δ)) bits) is the source's global statement. The local algorithms of
[Kshemkalyani2021NearOptimal] Thm 1.1 p. 2 (the row `base_4` ) and
[Kshemkalyani2025Almost] Thm 8.1 do not run unchanged under the global view
(it does not say which agents are co-located); their conditional reductions
were withdrawn by #362. `global_1` is [Kshemkalyani2025Almost] Thm 8.1, a
local SYNC statement, the same statement as `base_6`.

Graph and knowledge: any connected undirected anonymous port-labelled graph
without node memory ([Kshemkalyani2022GlobalJ] p. 2, p. 4 "The graph nodes do
not have memory"); `knowledge := .none`: the program knows none of n, m, k, Δ,
and reads the instance's degree bound D ≥ Δ (finding "degree bound D";
declared deviation).

Agents: k ≤ n (`count := .kLeN`), unique identifiers, `labelSpace := .team`:
labels in [0, k), the [1, k] of [Kshemkalyani2022GlobalJ] p. 4;
[Kshemkalyani2025Almost] p. 3 draws IDs from [1, k^O(1)], read over [0, k)
(narrower, upper rows easier). The identifier is charged clog2 k bits (finding
"identifier charge"); for `lb_global_1` this charge is
[Kshemkalyani2022GlobalJ] Thm 2.3's own proof (p. 5: "we count this memory
space for the identifier"). A cycle with O(1) sub-cycles (p. 4) costs a
constant factor (E3); writes into a co-located robot's memory (p. 4) are not
modelled (finding N1, constant factor).

Start and time: arbitrary initial configuration (`initial := .arbitrary`,
rooted starts admitted); synchronous rounds; the goal is dispersed and frozen
from round t, the time the least such t (stabilisation finding); settled
robots stay ([Kshemkalyani2022GlobalJ] p. 10, [Kshemkalyani2025Almost] p. 6),
so the sources' settling time bounds it. Termination `.return_` and start
`.delay` are inert. The two open questions are text only. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_global familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_global : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_global familyGoal false parts_global

/-- The team belongs to the instance. -/
theorem model_global_teamAt (u : model_global.Algo) (w : model_global.World) :
    model_global.teamAt u w = model_global.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
