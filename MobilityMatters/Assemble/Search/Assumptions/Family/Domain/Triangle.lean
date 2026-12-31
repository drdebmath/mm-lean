module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain

@[expose] public section

/-!
# Domain `triangle`

The unit equilateral triangle, the robots at its centroid, the exit on its boundary
(`Search.TriangleExit`) [Chuangpishit2020Triangles].

The survey's assumption: `site/assumptions/a/evacuation--domain--triangle.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Triangle

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **The triangle**. -/
def meaning : Meaning where
  ok := fun w => TriangleExit w.hidden ∧ w.domain = unitTriangle ∧ w.hidden ∈ w.exits ∧
      w.start = Survey.EvacuationPolygons.triangleCentroid
  exitOn := fun w x => x ∈ w.domain
  speedRange := fun _ _ => True

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Triangle
