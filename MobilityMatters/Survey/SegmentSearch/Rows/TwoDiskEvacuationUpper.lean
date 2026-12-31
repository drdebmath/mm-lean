module

public import MobilityMatters.Formalization.Bound.SegmentSearch.TwoDiskEvacuation
public import MobilityMatters.Survey.SegmentSearch.DiskEvacuationUpper

@[expose] public section

/-!
# Booking the two-robot disk-evacuation upper row (task #2992)

The survey row `Claims.segment_search.obligation_Kranakis2026Disk_two_disk_evacuation_0_at_model`
(bound in `Formalization/Bound/SegmentSearch/TwoDiskEvacuation.lean` at the evacuation model
`modelEvac assumptions_two_disk_evacuation`) is discharged by
`MobilityMatters.Assemble.SegmentSearch.two_disk_evacuation_upper` (task #2976), which proves the
upper bound for every assumption set.

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| [Kranakis2026Disk] Thm 2.2 (p. 6), upper bound `2√3 + π/3` | `obligation_Kranakis2026Disk_two_disk_evacuation_0_discharged` | PROVED |
| [Kranakis2026Disk] Thm 2.2, exactness of the worst case | — | NOT FORMALISED |
| [Kranakis2026Disk] Def 3.1 | — | NOT FORMALISED |
| [Kranakis2026Disk] Thm 3.4 | — | NOT FORMALISED |

The lower row `obligation_lb_Kranakis2026Segment_two_disk_evacuation_0` is not touched here.
-/

namespace Claims.segment_search

/-- [Kranakis2026Disk] Theorem 2.2 (p. 6), upper bound: two speed-one robots with segment
visibility evacuate the unit disk within `2√3 + π/3` (at the bound model `modelEvac`). -/
theorem obligation_Kranakis2026Disk_two_disk_evacuation_0_discharged :
    obligation_Kranakis2026Disk_two_disk_evacuation_0_at_model :=
  MobilityMatters.Assemble.SegmentSearch.two_disk_evacuation_upper _

end Claims.segment_search
