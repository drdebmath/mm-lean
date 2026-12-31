module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots

@[expose] public section

/-!
# Robots `any`

Any number `k ≥ 1` of robots.

The survey's assumption: `site/assumptions/a/evacuation--robots--any.html`, `site/assumptions/a/linear-search--robots--any.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Any number `k ≥ 1` of robots**. -/
def meaning : Meaning where
  ok := fun k => Problems.RobotsAny k

end MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
