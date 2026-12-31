module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal
public import MobilityMatters.Survey.SubgraphCountingAgents.Goal

@[expose] public section

/-!
# The goal of the family `subgraphCountingAgents` (13 Nov 2026; read in a round, hub task 128, 17 Nov 2026)

The meaning of the goal of the family.  Part of the split of the graph-agent engine by assumption
(`ownscratch/assumption-split-agents/`).

**17 Nov 2026 (hub task 128, APPROVAL #128, D1).**  The goal is read **in a round** and asks for
**every node** to be reported: `holdsAtOf Tp e t` is `Survey.SubgraphCountingAgents.ReportsEveryNode`
on the positions and the counts of the agents in round `t` -- every node carries an agent, and every
agent reports the number of butterflies (bipartite topology) or triangles (otherwise) through the
node it stands on.  The papers ask for the count at every node: "The agents compute the number of
butterflies associated with each node (local count)" ([Chand2025Butterfly], §2.2, p. 2); "count the
number of triangles with a given node as a vertex" ([Chand2026Triangle], Problem 1(a), p. 4).  A run
meets the goal when it holds in some round (`readOf`), and the engine's time is the first such round
(the papers' "number of rounds required to achieve the goal", [Chand2026Triangle], §III).

| | before | now |
|---|---|---|
| `holdsAt e t` | `readOf e`: did not read the round, so the engine's time was `0` for every algorithm that solves | `holdsAtOf Tp e t`: every node reported in round `t` |
| the nodes | only the nodes the agents stand on: the agents could gather on one node and report its count | every node carries an agent (`ReportsEveryNode`, first half) |
| `read e` | `∃ T, ∀ i, (algorithmOutput e T i).count = some (count (agentPosition e T i))` | `∃ t, holdsAtOf Tp e t` |

The termination axis (`termination := .return_`) is not read by this goal: the papers ask for no
return or halting of the counting itself.

| source | Lean name | status |
|---|---|---|
| the count at a node, with the topology | `countOf` | DEFINED |
| the goal in a round (APPROVAL #128, D1) | `holdsAtOf` | DEFINED |
| the goal on a run | `readOf` | DEFINED |
| the run reading is the goal in some round | `readOf_iff` | PROVED |
| in a round of the goal, every node carries an agent reporting its count | `holdsAtOf.exists_report` | PROVED |
-/

-- ## The meaning of the goal (13 Nov 2026; in a round, hub task 128, 17 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.SubgraphCountingAgents.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- The **count at a node** of the instance, read with the topology: the number of butterflies
through it on a bipartite topology, of triangles otherwise. -/
noncomputable def countOf (Tp : Model.Topology.Meaning) (w : GraphAgentInstance) (v : Fin w.n) : ℕ :=
  letI := w.hAdj
  bif Tp.bipartite then Specs.butterfliesAt w.H v else Specs.trianglesAt w.H v

/-- The goal of the family **in the round `t`** of a run, read with the topology: every node carries
an agent, and every agent reports the count (`countOf`) of the node it stands on
(`Survey.SubgraphCountingAgents.ReportsEveryNode`; APPROVAL #128, D1). -/
noncomputable def holdsAtOf (Tp : Model.Topology.Meaning) {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (e : GraphAgentExecution a w) (t : ℕ) : Prop :=
  Survey.SubgraphCountingAgents.ReportsEveryNode (countOf Tp w) (agentPosition e t)
    (fun i => (algorithmOutput e t i).count)

/-- The goal of the family on a run, read with the topology: every node is reported in some round
([Chand2025Butterfly], §2.2; [Chand2026Triangle], Problem 1(a)). -/
noncomputable def readOf (Tp : Model.Topology.Meaning) {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (e : GraphAgentExecution a w) : Prop :=
  ∃ t, holdsAtOf Tp e t

/-- **The run reading is the goal in some round.** -/
theorem readOf_iff (Tp : Model.Topology.Meaning) {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (e : GraphAgentExecution a w) :
    readOf Tp e ↔ ∃ t, holdsAtOf Tp e t :=
  Iff.rfl

/-- **In a round of the goal, every node carries an agent reporting its count.** -/
theorem holdsAtOf.exists_report {Tp : Model.Topology.Meaning} {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} {e : GraphAgentExecution a w} {t : ℕ} (h : holdsAtOf Tp e t)
    (v : Fin w.n) :
    ∃ i, agentPosition e t i = v ∧ (algorithmOutput e t i).count = some (countOf Tp w v) :=
  Survey.SubgraphCountingAgents.ReportsEveryNode.exists_report h v

/-- **The goal of the family `subgraphCountingAgents`**: in a round, every node is reported in that
round (`holdsAtOf`); on a run, in some round (`readOf`). -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.subgraphCountingAgents = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.subgraphCountingAgents = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.subgraphCountingAgents = .rendezvous)
  holdsAt := fun _ _ Tp {_} {_} e t =>
      holdsAtOf Tp e t
  read := fun _ _ Tp _ _ e =>
      readOf Tp e

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.SubgraphCountingAgents.Goal
