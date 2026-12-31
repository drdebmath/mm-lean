module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots

@[expose] public section

/-!
# Robots `one`

One robot.

The survey's assumption: `site/assumptions/a/linear-search--robots--one.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Robots.One

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **One robot**. -/
def meaning : Meaning where
  ok := fun k => Problems.RobotsOne k

end MobilityMatters.Assemble.Search.Assumptions.Family.Robots.One
