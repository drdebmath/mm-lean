module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family `blackHoleSearch` (13 Nov 2026)

The meaning of the goal of the family.  Part of the split of the graph-agent engine by assumption
(`ownscratch/assumption-split-agents/`).
-/

-- ## The meaning of the goal (13 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.BlackHoleSearch.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- **The goal of the family `blackHoleSearch`**: the old arms of `GraphAgentGoal.holdsAt` and of the task's
reading in `assemble`. -/
noncomputable def meaning : Family.Goal.Meaning where
  live := true
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.blackHoleSearch = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.blackHoleSearch = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.blackHoleSearch = .rendezvous)
  holdsAt := fun T K Tp {a} {w} e t =>
      ∃ i, (e.conf t i).1.1 = w.blackHole
  read := fun T K Tp a w e =>
      ∃ t i, (e.conf t i).1.1 = w.blackHole

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.BlackHoleSearch.Goal
