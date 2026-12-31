module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal
public import MobilityMatters.Survey.GatheringGraphs.Goal

@[expose] public section

/-!
# The goal of the family `gatheringGraphs` (13 Nov 2026)

The meaning of the goal of the family.  Part of the split of the graph-agent engine by assumption
(`ownscratch/assumption-split-agents/`).
-/

-- ## The meaning of the goal (13 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GatheringGraphs.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- The goal of the family on a run, read with the termination (the old `gatheringGraphsRead`). -/
noncomputable def readOf (T : Family.Termination.Meaning) {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (e : GraphAgentExecution a w) : Prop :=
  T.sel (Survey.GatheringGraphs.Gathers (goodTeamOf (p := a.program) (w := w)) (agentPosition e))
    (Survey.GatheringGraphs.TerminatingGathersWithDetection (goodTeamOf (p := a.program) (w := w))
      (agentPosition e) (fun t i => flagOf (algorithmOutput e t i)))
    (Survey.GatheringGraphs.GathersWithDetection (goodTeamOf (p := a.program) (w := w))
      (agentPosition e) (fun t i => flagOf (algorithmOutput e t i)))

/-- **The goal of the family `gatheringGraphs`**: the old arms of `GraphAgentGoal.holdsAt` and of the task's
reading in `assemble`. -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.gatheringGraphs = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.gatheringGraphs = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.gatheringGraphs = .rendezvous)
  holdsAt := fun T K Tp {a} {w} e t =>
      let good := goodTeamOf (p := a.program) (w := w)
      T.sel (Survey.GatheringGraphs.GatheredIn good (agentPosition e t))
        (∃ v, (∀ t' ≥ t, ∀ i ∈ good, (agentPosition e t') i = v) ∧
          (∀ i ∈ good, flagOf (algorithmOutput e t i)))
        (∃ v, (∀ i ∈ good, (agentPosition e t) i = v) ∧
          (∀ i ∈ good, flagOf (algorithmOutput e t i)))
  read := fun T K Tp a w e =>
      readOf T e

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GatheringGraphs.Goal
