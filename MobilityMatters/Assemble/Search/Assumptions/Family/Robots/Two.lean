module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots

@[expose] public section

/-!
# Robots `two`

Two robots.

The survey's assumption: `site/assumptions/a/evacuation--robots--two.html`, `site/assumptions/a/linear-search--robots--two.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Two robots**. -/
def meaning : Meaning where
  ok := fun k => Problems.RobotsTwo k

end MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
