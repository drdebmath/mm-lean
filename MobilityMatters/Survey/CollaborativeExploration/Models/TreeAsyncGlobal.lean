module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollaborativeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `tree_async_global` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Trees, asynchronous, complete communication"
of the family `collaborative-exploration`, as the survey records them:
`communication = global`, `connectivity = free`, `direction = undirected`,
`dynamics = static`, `node-ids = labelled`, `topology = tree`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_tree_async_global : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .global
  timing := .async
  nodeMemory := .none
  nodeIds := .labelled
  topology := .tree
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
  -- the label space: Fraigniaud2006Collective / Dereniowski2015Fast: "Agents have unique
  -- identifiers, which allows agents located at the same node and having the same exploration
  -- history to differentiate their actions" (range unspecified; memory not measured)
  labelSpace := .any

/-- The **meanings of the assumptions** of the variant "Trees, asynchronous,
complete communication" of the family `collaborative-exploration`: one value
file per assumption the engine reads, and the goal of the family (the split of
the engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_tree_async_global : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning

/-- The **model** of the variant "Trees, asynchronous, complete communication"
of the family `collaborative-exploration`: a team of agents visits every node
of the graph ([Fraigniaud2006Collective]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 182, ruling of 19 Nov 2026): [Cosson2023BFDN] p.1, §4.2 Prop. 6 p.13;
[Cosson2024Potential] p.1, §3.1 p.14, Thm 4.1 p.18; [Cosson2025Asynchronous]
Table 1 p.3, §3.1 pp.7-8, Thm 3.2 p.8; [Cosson2026Polylog] (preprint) Thm 1.1
p.2.

Graph: a tree, undirected, port-labelled, labelled nodes, no node memory:
`topology := .tree`, `nodeIds := .labelled`, `nodeMemory := .none`. Start: all
agents at the root (Cos25 p.7 "Initially, at t = 0, all robots are located at
the root"; Potential p.14): `initial := .rooted`; the start delay is subsumed
by the activation adversary.

Agents: "robots are indexed by i in [k]" (Cos25 p.8), with unbounded memory
(Cos25 p.7 "infinite internal memory"; Potential p.1, Polylog p.1): labels
`.any`, memory not measured. Team: any k ≥ 1 (`team := .any`); Polylog Thm 1.1
assumes k ≥ 2, and k = 1 is met by depth-first search in 2(n-1) moves. The
program is given D ≥ Δ (engine finding D-bound), which the sources do not
give.

Adversary and time: `moveBound`
(`MobilityMatters/Assemble/CollaborativeExploration.lean`, l.28-35) quantifies
over fair (`Timing.Async`) and `sequential` executions (at most one agent per
round, `MobilityMatters/Assemble/CollaborativeExplorationCore.lean`, l.40-45):
the adversary of ACTE ("At each round t, an omniscient adversary chooses one
robot i(t)", Cos25 p.7; "completely adversarial", Potential p.14; "for every
activation sequence", Polylog Thm 1.1). Fair SSYNC with atomic cycles (A1) is
harmless: S1-S4 are "consecutive instantaneous steps" (Cos25 p.7); fairness
only restricts the adversary, and the lower bound uses finite prefixes. BFDN
Prop. 6 lets any subset move; sequential is a special case.

Measure: `moves e T` (`CollaborativeExplorationCore.lean`, l.24-38) counts
activations, a stay included, up to the first round with `TeamExploresBy`; the
sources charge the same (Cos25 rule S4 p.7; BFDN A(M) = (1/k) Σ M_t^i p.13).
The rows read `movesAtMost`; `epochs = true` is not read by them.

Goal: occupancy (`TeamExploresBy`, the family goal); no return (BFDN p.13 "we
no longer require that the robots return"; Potential p.14). The sources end
later: a node is visited "when the adversary has activated a robot located at
u" (Cos25 p.8), "all nodes have been mined" (Potential p.14), so their upper
bounds imply the rows. Termination `.return_` is inert (the goal does not read
it).

Communication (engine finding GA-global, fixed by hub task 362, 26 Nov 2026):
`communication := .global` is read with the global view
(`Communication/Global.lean`, `glob := true`; runs follow
`graphAgentSystemG true` ): every agent reads the lights of every other agent,
wherever it is; the view gives no positions, and there are no whiteboards.
Every source assumes complete communication (BFDN p.1; Potential p.1 "share at
all times a common map"; Cos25 p.7 "one round of all-to-all communication";
Polylog p.1 "unrestricted communication"). The upper rows (BFDN Prop. 6,
Potential Thm 4.1, Polylog Thm 1.1, and the upper half of the time optimality)
need the sources' shared map, which the programs must keep in their lights:
STATED ONLY, open in the model.

Lower bound (Cos25 Thm 3.2 p.8, `MoveRegretLower`, row
`obligation_lb_Cosson2025Asynchronous_tree_async_global_0`, proved in the
model): it holds for centralised and distributed algorithms (Cos25 Table 1
p.3), and local programs are among them; the transfer is argued, not settled:
the occupancy goal ends before the sources' visits, the gap being the cost of
bringing activated robots to the at most k occupied, unvisited nodes (with
retargeting, not shown to be lower order); stays are allowed; the view adds
`arrival` ports (engine finding E4); the program gets D ≥ Δ. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleT axes_tree_async_global familyGoal true` of the
-- old engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_tree_async_global : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT axes_tree_async_global familyGoal true parts_tree_async_global

/-- The team belongs to the instance. -/
theorem model_tree_async_global_teamAt (u : model_tree_async_global.Algo) (w : model_tree_async_global.World) :
    model_tree_async_global.teamAt u w = model_tree_async_global.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeT_teamAt _ _ _ _ u w

end MobilityMatters.Survey.CollaborativeExploration.Models
