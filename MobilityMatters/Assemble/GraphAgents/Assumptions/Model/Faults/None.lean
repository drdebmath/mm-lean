module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults

@[expose] public section

/-!
# Faults `none`

No faults: every agent follows the algorithm.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--faults--none.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Faults `none`**. -/
def meaning : Meaning where
  isNone := (MobilityMatters.Common.Faults.none = .none)
  execOk := fun _ _ {_} {_} _ e => MobilityMatters.Common.NoFaults e
  execOkG := fun b _ _ {_} {_} _ e => MobilityMatters.Common.NoFaults (e.viewAs b)

/-- The plain reading of the guard. -/
theorem isNone_iff : meaning.isNone ↔ True := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
