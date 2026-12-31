module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain

@[expose] public section

/-!
# Domain `line`

The line (the `x`-axis of the plane), the robots at its origin, the exit at distance at least `1`
(`Search.LineExit`) [BaezaYates1993Searching]; with distinct speeds robot `0` has speed `1` and
robot `1` a speed `v ≤ 1` [Bampas2019Speeds].

The survey's assumption: `site/assumptions/a/evacuation--domain--line.html`, `site/assumptions/a/linear-search--domain--line.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Line

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **The line**. -/
def meaning : Meaning where
  ok := fun w => w.hidden 1 = 0 ∧ LineExit (w.hidden 0) ∧ w.domain = lineAxis ∧
      w.start = 0 ∧ w.hidden ∈ w.exits
  exitOn := fun w x => x ∈ w.domain
  speedRange := fun _ v => v 0 = 1 ∧ v 1 ≤ 1 ∧ ∀ i, 2 ≤ i → v i = 1
  line := true

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Line
