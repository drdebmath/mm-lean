module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal
public import MobilityMatters.Survey.Exploration.Goal

@[expose] public section

/-!
# The goal of the family `exploration` (13 Nov 2026)

The meaning of the goal of the family.  Part of the split of the graph-agent engine by assumption
(`ownscratch/assumption-split-agents/`).
-/

-- ## The meaning of the goal (13 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- **The goal of the family `exploration`**: the old arms of `GraphAgentGoal.holdsAt` and of the task's
reading in `assemble`. -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.exploration = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.exploration = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.exploration = .rendezvous)
  holdsAt := fun T K Tp {a} {w} e t =>
      have hk : 0 < a.program.agents := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) a.program.hagents
      let walk := fun s => (e.conf s ⟨0, hk⟩).1.1
      T.sel (Problems.CoversBy walk t ∧ Problems.HaltsAt walk t ∧ walk t = walk 0)
        (Problems.CoversBy walk t ∧ Problems.HaltsAt walk t) (Problems.CoversBy walk t)
  read := fun T K Tp a w e =>
      have hk : 0 < a.program.agents :=
        Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) a.program.hagents
      T.goal (fun t => (e.conf t ⟨0, hk⟩).1.1)

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal
