module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication

@[expose] public section

/-!
# Communication `none`

No communication: an agent observes only the number of agents at its node.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--communication--none.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Communication `none`**. -/
def meaning : Meaning where
  isNone := (MobilityMatters.Assemble.GraphAgents.Communication.none = .none)

/-- The plain reading of the guard. -/
theorem isNone_iff : meaning.isNone ↔ True := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
