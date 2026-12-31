module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Survey.LeaderElectionAgents.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family (13 Nov 2026; read in a round, hub task 129, 17 Nov 2026)

The reading of the goal of the family on an execution.  Part of the split of the graph-agent
engine by assumption (`ownscratch/assumption-split-agents/`).

**17 Nov 2026 (hub task 129, APPROVAL #129, D1).**  The goal is read **in a round**:
`leaderElectionAgentsHoldsAt e t` says that from round `t` on exactly one fixed agent carries
the leader flag (`Survey.LeaderElectionAgents.StableFrom` of the flags), so the engine's time
(`leastTime`, the first round in which `holdsAt` holds) is the round from which the election
holds for good.  Before, `holdsAt` was the run reading itself, which does not read the round,
so the time was `0` for every algorithm that solves.  The run reading `read` is unchanged
(`leaderElectionAgentsRead`), and it is the goal in some round
(`leaderElectionAgentsRead_iff`).

| source | Lean name | status |
|---|---|---|
| the goal on a run ([Kshemkalyani2024AgentLE], Abstract) | `leaderElectionAgentsRead` | DEFINED (unchanged) |
| the goal in a round (APPROVAL #129, D1) | `leaderElectionAgentsHoldsAt` | DEFINED |
| the goal, once it holds, holds in every later round | `leaderElectionAgentsHoldsAt_mono` | PROVED |
| the run reading is the goal in some round | `leaderElectionAgentsRead_iff` | PROVED |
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

/-- The **goal** of the family `leader-election-agents`, read on an execution: from
some round on, exactly one agent -- the same one -- is the leader, and every other
agent knows that it is not ([Kshemkalyani2024AgentLE], Abstract). -/
noncomputable def leaderElectionAgentsRead {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (e : GraphAgentExecution a w) : Prop :=
  Specs.ElectsLeader (fun t i => flagOf (algorithmOutput e t i))

/-- The **goal** of the family `leader-election-agents`, read **in the round `t`** of an
execution: from round `t` on, exactly one agent -- the same one -- carries the leader flag
(`Survey.LeaderElectionAgents.StableFrom`; APPROVAL #129, D1). -/
noncomputable def leaderElectionAgentsHoldsAt {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (e : GraphAgentExecution a w) (t : ℕ) : Prop :=
  Survey.LeaderElectionAgents.StableFrom (fun t i => flagOf (algorithmOutput e t i) = true) t

/-- **The goal in a round holds in every later round** (the convention of APPROVAL #125 and
#129). -/
theorem leaderElectionAgentsHoldsAt_mono {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {e : GraphAgentExecution a w} {t t' : ℕ} (h : leaderElectionAgentsHoldsAt e t)
    (htt' : t ≤ t') : leaderElectionAgentsHoldsAt e t' :=
  Survey.LeaderElectionAgents.StableFrom.mono h htt'

/-- **The run reading is the goal in some round.** -/
theorem leaderElectionAgentsRead_iff {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) :
    leaderElectionAgentsRead e ↔ ∃ t, leaderElectionAgentsHoldsAt e t :=
  Iff.rfl

end MobilityMatters.Assemble.GraphAgents

-- ## The meaning of the goal (13 Nov 2026; in a round, hub task 129, 17 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.LeaderElectionAgents.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- **The goal of the family `leaderElectionAgents`**: in a round, the election holds from
that round on with one fixed leader (`leaderElectionAgentsHoldsAt`); on a run, it holds from
some round on (`leaderElectionAgentsRead`). -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.leaderElectionAgents = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.leaderElectionAgents = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.leaderElectionAgents = .rendezvous)
  holdsAt := fun _ _ _ {_} {_} e t =>
      leaderElectionAgentsHoldsAt e t
  read := fun _ _ _ _ _ e =>
      leaderElectionAgentsRead e

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.LeaderElectionAgents.Goal
