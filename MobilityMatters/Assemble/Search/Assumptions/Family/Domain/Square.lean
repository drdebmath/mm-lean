module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain

@[expose] public section

/-!
# Domain `square`

The unit square, the robots at its centre, the exit on its boundary (`Search.SquareExit`)
[Chuangpishit2020Triangles].

The survey's assumption: `site/assumptions/a/evacuation--domain--square.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Square

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **The square**. -/
def meaning : Meaning where
  ok := fun w => SquareExit w.hidden ∧ w.domain = unitSquare ∧ w.hidden ∈ w.exits ∧
      w.start = Survey.EvacuationPolygons.squareCentroid
  exitOn := fun w x => x ∈ w.domain
  speedRange := fun _ _ => True

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Square
