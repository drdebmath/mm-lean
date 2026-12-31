module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain

@[expose] public section

/-!
# Domain `circle`

The closed fence: the circle of circumference `ℓ` [Czyzowicz2011Patrolling].

The survey's assumption: `site/assumptions/a/patrolling--domain--circle.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Circle

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **The circle**. -/
def meaning : Meaning where
  ok := fun w => w.domain = circlePlane w.len ∧ w.fence = w.domain ∧ w.start ∈ w.domain
  exitOn := fun w x => x ∈ w.domain
  speedRange := fun _ _ => True
  closedFence := true

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Circle
