module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal

@[expose] public section

/-! Asynchronous rendezvous counts a node meeting or a swap in one round (task 309, D1). -/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.GoalAsync

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.rendezvous = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.rendezvous = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.rendezvous = .rendezvous)
  holdsAt := fun T K Tp {a} {w} e t =>
      ∃ i j, i ∈ (goodTeamOf (p := a.program) (w := w)) ∧
        j ∈ (goodTeamOf (p := a.program) (w := w)) ∧
        i ≠ j ∧ ((e.conf t i).1.1 = (e.conf t j).1.1 ∨
          ((e.conf t i).1.1 = (e.conf (t + 1) j).1.1 ∧ (e.conf t j).1.1 = (e.conf (t + 1) i).1.1))
  read := fun T K Tp a w e =>
      ∃ t i j, i ≠ j ∧ ((e.conf t i).1.1 = (e.conf t j).1.1 ∨
          ((e.conf t i).1.1 = (e.conf (t + 1) j).1.1 ∧ (e.conf t j).1.1 = (e.conf (t + 1) i).1.1))

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.GoalAsync
