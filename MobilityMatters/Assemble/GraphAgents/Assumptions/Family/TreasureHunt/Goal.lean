module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Survey.TreasureHunt.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family (13 Nov 2026)

The reading of the goal of the family on an execution, moved verbatim from
`Assemble/GraphAgents.lean` (full name kept).  Part of the split of the graph-agent engine by
assumption (`ownscratch/assumption-split-agents/`).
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

/-- The **goal** of the family `treasure-hunt`, read on an execution: the hunter
reaches the treasure ([TaShma2014Deterministic]). -/
noncomputable def treasureHuntRead {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : Prop :=
  have hk : 0 < a.program.agents :=
    Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) a.program.hagents
  Specs.FindsTreasure (fun t => agentPosition e t ⟨0, hk⟩) w.treasure

end MobilityMatters.Assemble.GraphAgents

-- ## The meaning of the goal (13 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.TreasureHunt.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- **The goal of the family `treasureHunt`**: the old arms of `GraphAgentGoal.holdsAt` and of the task's
reading in `assemble`. -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.treasureHunt = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.treasureHunt = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.treasureHunt = .rendezvous)
  holdsAt := fun T K Tp {a} {w} e t =>
      treasureHuntRead e
  read := fun T K Tp a w e =>
      treasureHuntRead e

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.TreasureHunt.Goal
