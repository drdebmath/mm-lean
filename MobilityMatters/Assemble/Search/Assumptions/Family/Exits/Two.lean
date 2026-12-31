module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits

@[expose] public section

/-!
# Exits `two`

Two exits, both exits of the domain, at the known distance `w.sep` [Pattanayak2018TwoExits].

The survey's assumption: `site/assumptions/a/evacuation--exits--two.html`, `site/assumptions/a/chauffeuring--exits--two.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Exits.Two

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Two exits**. -/
def meaning : Meaning where
  ok := fun exitOn w => Problems.TwoExits w.exits ∧ (∀ x ∈ w.exits, exitOn w x) ∧
      ∀ x ∈ w.exits, ∀ y ∈ w.exits, x ≠ y → dist x y = w.sep

end MobilityMatters.Assemble.Search.Assumptions.Family.Exits.Two
