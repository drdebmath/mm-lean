module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family `dispersion` (13 Nov 2026)

The meaning of the goal of the family.  Part of the split of the graph-agent engine by assumption
(`ownscratch/assumption-split-agents/`).
-/

-- ## The meaning of the goal (13 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- **The goal of the family `dispersion`**: the old arms of `GraphAgentGoal.holdsAt` and of the task's
reading in `assemble`. -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.dispersion = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.dispersion = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.dispersion = .rendezvous)
  holdsAt := fun T K Tp {a} {w} e t =>
      let good := goodTeamOf (p := a.program) (w := w)
      (∀ i j, i ∈ good → j ∈ good → i ≠ j →
        (agentPosition e t) i ≠ (agentPosition e t) j) ∧
        (∀ t' ≥ t, ∀ i ∈ good, (agentPosition e t') i = (agentPosition e t) i)
  read := fun T K Tp a w e =>
      GoodDisperses (goodTeam (a := a) (w := w)) (trajectory e)

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal
