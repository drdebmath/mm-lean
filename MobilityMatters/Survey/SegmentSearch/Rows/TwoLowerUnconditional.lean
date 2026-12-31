module

public import MobilityMatters.Survey.SegmentSearch.Rows.TwoKnownLower
public import MobilityMatters.Survey.SegmentSearch.Rows.TwoUnknownLower
public import MobilityMatters.Survey.SegmentSearch.Lemmas.ShorelineTwoLowerProof

@[expose] public section

/-!
# Two robots: the lower bounds for known and unknown distance, without hypothesis (task #6838)

`Rows/TwoKnownLower.lean` (#6829) and `Rows/TwoUnknownLower.lean` (#6824) prove the two lower rows from
the hypothesis `ShorelineTwoLower`, which is [Dobrev2020Shoreline] Theorem 3 (p. 89), quoted as
[Kranakis2026Segment] Theorem 2.4 (p. 6). `shorelineTwoLower` (`Lemmas/ShorelineTwoLowerProof.lean`,
#6828) proves that theorem. This file applies the two rows to it, so the hypothesis is discharged.

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| [Dobrev2020Shoreline] Thm 3 (p. 89) = [Kranakis2026Segment] Thm 2.4 (p. 6) | `shorelineTwoLower` | PROVED (imported, #6828) |
| [Kranakis2026Segment] Thm 2.1 (p. 3), lower bound `1 + √3 + π/6` | `Claims.segment_search.obligation_lb_Kranakis2026Segment_two_known_0_discharged` | PROVED |
| [Kranakis2026Segment] Thm 3.2 (p. 10), lower bound `√3 + π/6 + √17/4` | `Claims.segment_search.obligation_lb_Kranakis2026Segment_two_unknown_0_discharged` | PROVED |
-/

namespace Claims.segment_search
open MobilityMatters.Assemble.SegmentSearch

/-- PROVED. [Kranakis2026Segment] Theorem 2.1 (p. 3), lower bound: for every known `d > 0`, every pair
of robots that sees all targets at distance `d` has, for each `ε > 0`, a target with ratio at least
`1 + √3 + π/6 - ε`. The hypothesis `ShorelineTwoLower` ([Dobrev2020Shoreline] Theorem 3, p. 89) is
discharged by `shorelineTwoLower` (#6828). -/
theorem obligation_lb_Kranakis2026Segment_two_known_0_discharged :
    obligation_lb_Kranakis2026Segment_two_known_0_at_model :=
  obligation_lb_Kranakis2026Segment_two_known_0_of_shoreline shorelineTwoLower

/-- PROVED. [Kranakis2026Segment] Theorem 3.2 (p. 10): every pair of robots that sees all targets on
the circles of radii `1/8`, `1/4` and `1` has, for each `ε > 0`, a target with ratio at least
`√3 + π/6 + √17/4 - ε`. The hypothesis `ShorelineTwoLower` ([Dobrev2020Shoreline] Theorem 3, p. 89) is
discharged by `shorelineTwoLower` (#6828). -/
theorem obligation_lb_Kranakis2026Segment_two_unknown_0_discharged :
    obligation_lb_Kranakis2026Segment_two_unknown_0_at_model :=
  obligation_lb_Kranakis2026Segment_two_unknown_0_of_shoreline shorelineTwoLower

end Claims.segment_search
