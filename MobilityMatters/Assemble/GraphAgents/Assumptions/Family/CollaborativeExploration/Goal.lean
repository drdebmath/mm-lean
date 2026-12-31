module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Survey.CollaborativeExploration.Goal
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

/-- The **goal** of the family `collaborative-exploration`, read on an execution:
the team visits every node of the graph ([Fraigniaud2006Collective], §1). -/
noncomputable def collaborativeExplorationRead {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (e : GraphAgentExecution a w) : Prop :=
  Survey.CollaborativeExploration.Explores (agentPosition e)

end MobilityMatters.Assemble.GraphAgents

-- ## The meaning of the goal (13 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- **The goal of the family `collaborativeExploration`**: the old arms of `GraphAgentGoal.holdsAt` and of the task's
reading in `assemble`. -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.collaborativeExploration = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.collaborativeExploration = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.collaborativeExploration = .rendezvous)
  holdsAt := fun T K Tp {a} {w} e t =>
      Specs.TeamExploresBy (agentPosition e) t
  read := fun T K Tp a w e =>
      collaborativeExplorationRead e

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal
