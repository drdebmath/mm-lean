module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain

@[expose] public section

/-!
# Domain `rays`

The star of `m ≥ 2` rays, the robots at the junction, the target on a ray at distance at least `1`
(`Search.RaysExit`) [BaezaYates1993Searching].

The survey's assumption: `site/assumptions/a/evacuation--domain--rays.html`, `site/assumptions/a/linear-search--domain--rays.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Rays

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **The star of rays**. -/
def meaning : Meaning where
  ok := fun w => 2 ≤ w.rays ∧ w.ray < w.rays ∧ 1 ≤ w.radius ∧
      w.hidden = rayPoint w.rays w.ray w.radius ∧ w.domain = starPlane w.rays ∧
      w.start = 0 ∧ w.hidden ∈ w.exits
  exitOn := fun w x => x ∈ w.domain
  speedRange := fun _ _ => True
  rays := true

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Rays
