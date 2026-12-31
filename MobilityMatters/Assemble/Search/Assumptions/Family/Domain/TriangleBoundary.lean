module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain

@[expose] public section

/-!
# Domain `triangle-boundary`

The unit equilateral triangle, the robots at a point of its boundary
(`Search.TriangleBoundaryExit`) [Czyzowicz2015Wireless].

The survey's assumption: `site/assumptions/a/evacuation--domain--triangle-boundary.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain.TriangleBoundary

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **The boundary of the triangle**. -/
def meaning : Meaning where
  ok := fun w => TriangleBoundaryExit w.domain w.start w.hidden ∧ w.hidden ∈ w.exits ∧
      w.domain = unitTriangle
  exitOn := fun w x => x ∈ w.domain
  speedRange := fun _ _ => True
  boundaryStart := true

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain.TriangleBoundary
