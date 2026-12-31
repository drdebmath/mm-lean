module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain

@[expose] public section

/-!
# Domain `square-boundary`

The unit square, the robots at a point of its boundary (`Search.SquareBoundaryExit`)
[Czyzowicz2015Wireless].

The survey's assumption: `site/assumptions/a/evacuation--domain--square-boundary.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain.SquareBoundary

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **The boundary of the square**. -/
def meaning : Meaning where
  ok := fun w => SquareBoundaryExit w.start w.hidden ∧ w.domain = unitSquare ∧
      w.hidden ∈ w.exits
  exitOn := fun w x => x ∈ w.domain
  speedRange := fun _ _ => True
  boundaryStart := true

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain.SquareBoundary
