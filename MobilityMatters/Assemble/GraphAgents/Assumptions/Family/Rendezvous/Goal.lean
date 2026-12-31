module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family `rendezvous` (13 Nov 2026)

The meaning of the goal of the family.  Part of the split of the graph-agent engine by assumption
(`ownscratch/assumption-split-agents/`).
-/

-- ## The meaning of the goal (13 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- **The goal of the family `rendezvous`**: the old arms of `GraphAgentGoal.holdsAt` and of the task's
reading in `assemble`. -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.rendezvous = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.rendezvous = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.rendezvous = .rendezvous)
  holdsAt := fun T K Tp {a} {w} e t =>
      ∃ i j, i ∈ (goodTeamOf (p := a.program) (w := w)) ∧
        j ∈ (goodTeamOf (p := a.program) (w := w)) ∧
        i ≠ j ∧ (e.conf t i).1.1 = (e.conf t j).1.1
  read := fun T K Tp a w e =>
      ∃ t i j, i ≠ j ∧ (e.conf t i).1.1 = (e.conf t j).1.1

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal
