module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Survey.Decontamination.Goal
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

/-- The **state** of the decontamination run in the round `t`: the node of every
agent, and the contaminated nodes. -/
noncomputable def decontaminationState {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (C : ℕ → Set (Fin w.n)) (t : ℕ) :
    Survey.Decontamination.State (Fin w.n) a.program.agents :=
  { pos := fun i => agentPosition e t i, contaminated := C t }

end MobilityMatters.Assemble.GraphAgents

-- ## The meaning of the goal (13 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Decontamination.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- The goal of the family on a run, read with the knowledge (the old `decontaminationRead`):
the network is decontaminated, its clean part stays connected, and, when the graph is unknown, the
strategy is monotone. -/
noncomputable def readOf (K : Family.Knowledge.Meaning) {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (e : GraphAgentExecution a w) : Prop :=
  letI := w.hAdj
  ∃ C : ℕ → Set (Fin w.n),
    Survey.Decontamination.Goal w.H (decontaminationState e C) ∧
      Survey.Decontamination.CleanConnected w.H (decontaminationState e C) ∧
      (K.isUnknown → Survey.Decontamination.Monotone (decontaminationState e C))

/-- **The goal of the family `decontamination`**: the old arms of `GraphAgentGoal.holdsAt` and of the task's
reading in `assemble`. -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.decontamination = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.decontamination = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.decontamination = .rendezvous)
  holdsAt := fun T K Tp {a} {w} e t =>
      readOf K e
  read := fun T K Tp a w e =>
      readOf K e

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Decontamination.Goal
