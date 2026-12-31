module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain

@[expose] public section

/-!
# Domain `disk`

The unit disk, the robots at its centre, the exit on its boundary circle (`Search.DiskExit`)
[Czyzowicz2014Evacuating]; with distinct speeds and every robot evacuating, robot `0` has speed `1`
and robot `1` a speed `v ≥ 1` [Lamprou2020Fast], otherwise every speed is `1`.

The survey's assumption: `site/assumptions/a/evacuation--domain--disk.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Disk

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **The disk**. -/
def meaning : Meaning where
  ok := fun w => DiskExit w.hidden ∧ w.domain = unitDisk ∧ w.start = 0 ∧ w.hidden ∈ w.exits
  exitOn := fun _ x => DiskExit x
  speedRange := fun all v => bif all then (v 0 = 1 ∧ 1 ≤ v 1 ∧ ∀ i, 2 ≤ i → v i = 1)
    else ∀ i, v i = 1

end MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Disk
