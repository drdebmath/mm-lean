module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge

@[expose] public section

/-!
# Knowledge `none`

The agents know nothing.

The survey's assumption: `site/assumptions/a/exploration--knowledge--none.html`, `site/assumptions/a/black-hole-search--knowledge--none.html`, `site/assumptions/a/bfs-agents--knowledge--none.html`, `site/assumptions/a/leader-election-agents--knowledge--none.html`, `site/assumptions/a/mds-agents--knowledge--none.html`, `site/assumptions/a/mis-agents--knowledge--none.html`, `site/assumptions/a/mst-agents--knowledge--none.html`, `site/assumptions/a/subgraph-counting-agents--knowledge--none.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Knowledge `none`**. -/
def meaning : Meaning where
  control := fun _ u => Nat.clog 2 u
  isUnknown := (MobilityMatters.Assemble.GraphAgents.Knowledge.none = .unknown)
  knowsBound := false

/-- The plain reading of the guard. -/
theorem isUnknown_iff : meaning.isUnknown ↔ False := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
