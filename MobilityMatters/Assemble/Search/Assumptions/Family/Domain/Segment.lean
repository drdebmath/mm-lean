module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain

@[expose] public section

/-!
# Domain `segment`

The open fence: the segment `[0, ℓ]` of the `x`-axis [Czyzowicz2011Patrolling].

The survey's assumption: `site/assumptions/a/patrolling--domain--segment.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Segment

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **The segment**. -/
def meaning : Meaning where
  ok := fun w => w.domain = segmentPlane w.len ∧ w.fence = w.domain ∧ w.start ∈ w.domain
  exitOn := fun w x => x ∈ w.domain
  speedRange := fun _ _ => True

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Segment
