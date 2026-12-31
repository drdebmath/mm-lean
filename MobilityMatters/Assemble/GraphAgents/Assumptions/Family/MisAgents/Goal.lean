module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Survey.MisAgents.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family (13 Nov 2026; read in a round, hub task 125, 17 Nov 2026)

The reading of the goal of the family on an execution.  Part of the split of the graph-agent
engine by assumption (`ownscratch/assumption-split-agents/`).

**17 Nov 2026 (hub task 125, APPROVAL #125, D1 and D2).**  The goal is read **in a round**:
`misAgentsHoldsAt e t` is `Survey.MisAgents.GoalAt` on the positions and the flags of the
agents -- a maximal independent set of the graph, every node of which carries an agent, the
flag of every agent saying whether its node is in the set, and the agents no longer moving,
from round `t` on.  A run meets the goal when it holds in some round (`misAgentsRead`).

| | before | now |
|---|---|---|
| `holdsAt e t` | `misAgentsRead e`: did not read the round, so the engine's time (`leastTime`, the first round in which `holdsAt` holds) was `0` for every algorithm that solves | `misAgentsHoldsAt e t`: the goal holds from round `t` on (`misAgentsHoldsAt_mono`) |
| the agents off the set | every agent on the set (`SettlesOn`: `Occupied ⊆ S`) | allowed, with flag `false` ([Pattanayak2024MIS] §2.1, PDF p. 4) |
| termination | not asked: the agents could keep moving inside the set | asked: the positions no longer change |
| `read e` | the old reading | `∃ t, misAgentsHoldsAt e t` |

| source | Lean name | status |
|---|---|---|
| the goal in a round (APPROVAL #125) | `misAgentsHoldsAt` | DEFINED |
| the goal on a run | `misAgentsRead` | DEFINED |
| the goal, once it holds, holds in every later round | `misAgentsHoldsAt_mono` | PROVED |
| the run reading is the goal in some round | `misAgentsRead_iff` | PROVED |
-/

namespace MobilityMatters.Assemble.GraphAgents

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open AtlasAxis

/-- The **goal** of the family `mis-agents`, read **in the round `t`** of an execution: from
round `t` on, the agents stand still on the nodes, every node of a maximal independent set
carries an agent, and every agent's flag says whether its node is in the set
(`Survey.MisAgents.GoalAt`; APPROVAL #125, D1 and D2). -/
noncomputable def misAgentsHoldsAt {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (t : ℕ) : Prop :=
  Survey.MisAgents.GoalAt w.H (agentPosition e)
    (fun t i => flagOf (algorithmOutput e t i) = true) t

/-- The **goal** of the family `mis-agents`, read on an execution: it holds in some round
([Kshemkalyani2024AgentLE], §5; [Pattanayak2024MIS] §2.1). -/
noncomputable def misAgentsRead {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : Prop :=
  ∃ t, misAgentsHoldsAt e t

/-- **The goal in a round holds in every later round**: the convention of APPROVAL #125, so
that the engine's time is the first round from which the goal holds for good. -/
theorem misAgentsHoldsAt_mono {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {e : GraphAgentExecution a w} {t t' : ℕ} (h : misAgentsHoldsAt e t) (htt' : t ≤ t') :
    misAgentsHoldsAt e t' :=
  Survey.MisAgents.GoalAt.mono h htt'

/-- **The run reading is the goal in some round.** -/
theorem misAgentsRead_iff {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : misAgentsRead e ↔ ∃ t, misAgentsHoldsAt e t :=
  Iff.rfl

end MobilityMatters.Assemble.GraphAgents

-- ## The meaning of the goal (13 Nov 2026; in a round, hub task 125, 17 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MisAgents.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- **The goal of the family `misAgents`**: in a round, the goal holds from that round on
(`misAgentsHoldsAt`); on a run, it holds in some round (`misAgentsRead`). -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.misAgents = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.misAgents = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.misAgents = .rendezvous)
  holdsAt := fun _ _ _ {_} {_} e t =>
      misAgentsHoldsAt e t
  read := fun _ _ _ _ _ e =>
      misAgentsRead e

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MisAgents.Goal
