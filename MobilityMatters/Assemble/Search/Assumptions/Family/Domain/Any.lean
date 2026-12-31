module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain

@[expose] public section

/-!
# Domain `any`

An unspecified bounded convex domain, an interior start, an exit on its frontier
(`Search.AnyDomainExit`); the fence is the domain.

The survey's assumption: `site/assumptions/a/evacuation--domain--any.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Any

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Any domain**. -/
def meaning : Meaning where
  ok := fun w => AnyDomainExit w.domain w.start w.hidden ∧ w.fence = w.domain ∧
      w.hidden ∈ w.exits
  exitOn := fun w x => x ∈ frontier w.domain
  speedRange := fun _ _ => True

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Any
