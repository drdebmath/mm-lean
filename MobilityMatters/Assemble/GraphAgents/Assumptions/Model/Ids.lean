module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The ids axis of the graph-agent families

The **meaning** of the identifiers of the agents: the labellings the instance may have (`Graphs.Ids.admits`) and the label an agent carries in its light (the old `visibleLabel`).

The value files are `Ids/{Anonymous,Homonymous,Unique}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the labellings of the instance -/
  admits : ∀ {k : ℕ}, (Fin k → ℕ) → Prop
  /-- the label an agent of the instance carries -/
  visible : (w : GraphAgentInstance) → Fin w.team → Option ℕ

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids
