module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits

@[expose] public section

/-!
# Exits `one`

The domain has exactly one exit.

The survey's assumption: `site/assumptions/a/evacuation--exits--one.html`, `site/assumptions/a/chauffeuring--exits--one.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **One exit**. -/
def meaning : Meaning where
  ok := fun _ w => Problems.OneExit w.exits

end MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
