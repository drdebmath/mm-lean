module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal
public import MobilityMatters.Survey.DynamicExploration.Goal

@[expose] public section

/-!
# The goal of the family `dynamicExploration` (13 Nov 2026)

The meaning of the goal of the family.  Part of the split of the graph-agent engine by assumption
(`ownscratch/assumption-split-agents/`).
-/

-- ## The meaning of the goal (13 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.DynamicExploration.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- The goal of the family on a run, read with the termination (the old `dynamicExplorationRead`). -/
noncomputable def readOf (T : Family.Termination.Meaning) {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (e : GraphAgentExecution a w) : Prop :=
  T.sel (Survey.DynamicExploration.Goal (fun _ => w.H) (agentPosition e))
    (Survey.DynamicExploration.TerminatingGoal (fun _ => w.H) (agentPosition e)
      (fun cfg i => ∀ t, agentPosition e t i = cfg i))
    (Survey.DynamicExploration.PerpetualGoal (fun _ => w.H) (agentPosition e))

/-- **The goal of the family `dynamicExploration`**: the old arms of `GraphAgentGoal.holdsAt` and of the task's
reading in `assemble`. -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.dynamicExploration = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.dynamicExploration = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.dynamicExploration = .rendezvous)
  holdsAt := fun T K Tp {a} {w} e t =>
      readOf T e
  read := fun T K Tp a w e =>
      readOf T e

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.DynamicExploration.Goal
