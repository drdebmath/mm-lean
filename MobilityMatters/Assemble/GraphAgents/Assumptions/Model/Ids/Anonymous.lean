module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids

@[expose] public section

/-!
# Ids `anonymous`

Anonymous agents: no label.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--ids--anonymous.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Ids `anonymous`**. -/
def meaning : Meaning where
  admits := fun _ => True
  visible := fun _ _ => none

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous
