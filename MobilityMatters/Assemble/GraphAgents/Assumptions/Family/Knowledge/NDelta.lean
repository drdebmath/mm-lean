module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge

@[expose] public section

/-!
# Knowledge `n-delta`

The agents know `n` and `Δ`.

The survey's assumption: `site/assumptions/a/bfs-agents--knowledge--n-delta.html`, `site/assumptions/a/leader-election-agents--knowledge--n-delta.html`, `site/assumptions/a/mds-agents--knowledge--n-delta.html`, `site/assumptions/a/mis-agents--knowledge--n-delta.html`, `site/assumptions/a/mst-agents--knowledge--n-delta.html`, `site/assumptions/a/subgraph-counting-agents--knowledge--n-delta.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.NDelta

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Knowledge `n-delta`**. -/
def meaning : Meaning where
  control := fun _ u => Nat.clog 2 u
  isUnknown := (MobilityMatters.Assemble.GraphAgents.Knowledge.nDelta = .unknown)
  knowsBound := false

/-- The plain reading of the guard. -/
theorem isUnknown_iff : meaning.isUnknown ↔ False := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.NDelta
