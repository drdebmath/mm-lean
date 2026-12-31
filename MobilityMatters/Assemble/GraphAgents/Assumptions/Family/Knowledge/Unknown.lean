module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge

@[expose] public section

/-!
# Knowledge `unknown`

The graph is unknown (decontamination).

The survey's assumption: `site/assumptions/a/decontamination--knowledge--unknown.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Unknown

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Knowledge `unknown`**. -/
def meaning : Meaning where
  control := fun _ u => Nat.clog 2 u
  isUnknown := (MobilityMatters.Assemble.GraphAgents.Knowledge.unknown = .unknown)
  knowsBound := false

/-- The plain reading of the guard. -/
theorem isUnknown_iff : meaning.isUnknown ↔ True := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Unknown
