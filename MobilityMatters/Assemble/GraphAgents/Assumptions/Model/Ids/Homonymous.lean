module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids

@[expose] public section

/-!
# Ids `homonymous`

Homonymous agents: labels, not necessarily distinct.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--ids--homonymous.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Homonymous

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Ids `homonymous`**. -/
def meaning : Meaning where
  admits := fun _ => True
  visible := fun w i => some (w.labels i)

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Homonymous
