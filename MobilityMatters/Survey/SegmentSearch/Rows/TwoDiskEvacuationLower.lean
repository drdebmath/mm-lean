module

public import MobilityMatters.Formalization.Bound.SegmentSearch.TwoDiskEvacuation
public import MobilityMatters.Survey.SegmentSearch.Rows.TwoLowerUnconditional

@[expose] public section

/-!
# Two-robot disk evacuation: the lower bound `1 + √3 + π/6` (task #7360)

The survey row `Claims.segment_search.obligation_lb_Kranakis2026Segment_two_disk_evacuation_0_at_model`:
every algorithm for two robots with segment visibility that evacuates the unit disk for every exit on
the unit circle has, for each `ε > 0`, an exit with evacuation time at least `1 + √3 + π/6 - ε`.

The bound is the survey's observation, not a theorem of a paper on evacuation: the exit is seen before
both robots reach it, so the search bound at known distance `d = 1` ([Kranakis2026Segment] Theorem 2.1,
p. 3) carries over. Two proved results are joined.

* `obligation_lb_Kranakis2026Segment_two_known_0_discharged` (#6838) at `d = 1`. Its model
  `modelKnown .all 2 1` has the same teams, the same targets (`‖x‖ = 1`) and the same detection as
  `modelEvac`; its cost is the detection time divided by `d = 1`.
* `evac_lb_row_of_known_needs` (`Assemble/SegmentSearch/DiskEvacuation.lean`, #351), which bounds the
  evacuation time from below by the detection time. The assumption lists of the two models
  (`task = search`, `task = evacuation`) are labels and may differ.

The row speaks of algorithms that solve every exit. Such algorithms exist: Theorem 2.2 of
[Kranakis2026Disk] (`Rows/TwoDiskEvacuationUpper.lean`) gives one with evacuation time at most
`2√3 + π/3`, so the row is not vacuous. The two bounds do not meet.

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| [Dobrev2020Shoreline] Thm 3 (p. 89) = [Kranakis2026Segment] Thm 2.4 (p. 6) | `shorelineTwoLower` | PROVED (imported, #6828) |
| [Kranakis2026Segment] Thm 2.1 (p. 3), lower bound, all `d > 0` | `Claims.segment_search.obligation_lb_Kranakis2026Segment_two_known_0_discharged` | PROVED (imported, #6838) |
| survey observation, from [Kranakis2026Segment] Thm 2.1 (p. 3) at `d = 1`, in the model of [Kranakis2026Disk] §1.1 (pp. 2–3) | `Claims.segment_search.obligation_lb_Kranakis2026Segment_two_disk_evacuation_0_discharged` | PROVED |

Hypotheses of the row theorem: none.
-/

namespace Claims.segment_search
open MobilityMatters.Assemble.SegmentSearch

/-- PROVED. Two robots with segment visibility that evacuate the unit disk for every exit on the unit
circle need, for each `ε > 0`, time at least `1 + √3 + π/6 - ε` for some exit. This is the search lower
bound of [Kranakis2026Segment] Theorem 2.1 (p. 3) at known distance `d = 1`, since the exit is seen no
later than both robots reach it. -/
theorem obligation_lb_Kranakis2026Segment_two_disk_evacuation_0_discharged :
    obligation_lb_Kranakis2026Segment_two_disk_evacuation_0_at_model :=
  evac_lb_row_of_known_needs (a' := assumptions_two_known) fun T hsol ε hε =>
    obligation_lb_Kranakis2026Segment_two_known_0_discharged 1 one_pos T
      (fun x => hsol x trivial) ε hε

end Claims.segment_search
