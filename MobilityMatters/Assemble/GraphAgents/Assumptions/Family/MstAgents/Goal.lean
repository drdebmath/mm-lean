module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Survey.MstAgents.Goal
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

/-- The **goal** of the family `mst-agents`, read on an execution: in some round,
the agents have built a minimum spanning tree of the graph, and every agent
recognises only the edges incident to the node it is on ([Chand2025Trees], §1). -/
noncomputable def mstAgentsRead {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : Prop :=
  letI := w.hAdj
  ∃ T, ∃ tree : SimpleGraph (Fin w.n),
    Specs.IsMST w.H w.weights tree ∧
      (∀ i, ∀ edge ∈ mstEdges (algorithmOutput e T i), edge.1 < w.n ∧ edge.2 < w.n) ∧
      (∀ i, ∀ edge ∈ mstEdges (algorithmOutput e T i),
        ∀ (h1 : edge.1 < w.n) (h2 : edge.2 < w.n),
        tree.Adj ⟨edge.1, h1⟩ ⟨edge.2, h2⟩ ∧
          ((agentPosition e T i).val = edge.1 ∨ (agentPosition e T i).val = edge.2)) ∧
      (∀ u v, tree.Adj u v →
        ∃ i, ∃ edge ∈ mstEdges (algorithmOutput e T i),
          (edge.1 = u.val ∧ edge.2 = v.val) ∨ (edge.1 = v.val ∧ edge.2 = u.val))

end MobilityMatters.Assemble.GraphAgents

-- ## The meaning of the goal (13 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MstAgents.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- **The goal of the family `mstAgents`**: the old arms of `GraphAgentGoal.holdsAt` and of the task's
reading in `assemble`. -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.mstAgents = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.mstAgents = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.mstAgents = .rendezvous)
  holdsAt := fun T K Tp {a} {w} e t =>
      mstAgentsRead e
  read := fun T K Tp a w e =>
      mstAgentsRead e

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MstAgents.Goal
