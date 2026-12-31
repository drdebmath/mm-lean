module

public import MobilityMatters.Survey.MutualVisibility.Rows.CrashOneAxis
public import MobilityMatters.Survey.MutualVisibility.Rows.CrashOneAxis.Part2

@[expose] public section

/-!
# Mutual visibility, lights, mobility faults, ASYNC, one axis: three colours suffice, one does not

Hub task #6808.  The row `obligation_optimal_colours_crash_one_axis` over the hand-written model
`model_crash_one_axis` (`CrashOneAxisSemantics.lean`, #827).  The row is the conjunction of the two
accepted rows of the variant, and the proof is their pair.

* **Upper half** (#6467, `Rows/CrashOneAxis.lean`): [Poudel2021FaultTolerant], Theorem 1.1, p. 117.
  One program with three colours solves every start of `N ≥ 3` robots in `O(N)` epochs.
* **Lower half** (#6807, `Rows/CrashOneAxis/Part2.lean`): no program with at most one colour solves
  every admitted start.  It is proved **through a mobility fault, under weak termination** (standing
  still), and not by the fault-free argument of [DiLuna2017Mutual], Section 7, pp. 54-55, which
  needs irrevocable termination.

**What the row does not say.**  The bounds do not meet: whether two colours suffice in ASYNC with
mobility faults stays open, so this is an interval (2 or 3 colours) and not a tight bound.  The two
halves also have different team classes: the upper half is for `N ≥ 3`, the lower half for programs
that must solve all admitted teams, two robots included.

| source | Lean name | status |
|---|---|---|
| row `obligation_optimal_colours_crash_one_axis` at `model_crash_one_axis` (2 or 3 colours) | `obligation_optimal_colours_crash_one_axis_discharged` | PROVED |
| [Poudel2021FaultTolerant] Theorem 1.1, p. 117 (upper half) | `Poudel2021FaultTolerant.obligation_Poudel2021FaultTolerant_crash_one_axis_0_discharged` | PROVED (imported, #6467) |
| one colour does not suffice, with mobility faults and weak termination (lower half) | `Part2.obligation_lb_DiLuna2017Mutual_crash_one_axis_0_discharged` | PROVED (imported, #6807; own argument) |
| [DiLuna2017Mutual] Section 7, pp. 54-55: one colour, fault-free, irrevocable termination | none | NOT STATED (the model has faults and reads termination as standing still) |
| two colours in ASYNC with mobility faults | none | NOT STATED (open question of the variant) |

**Declared deviations**: those of the two imported files, none new.  Non-vacuity of the lower half is
`Part2.lb_DiLuna2017Mutual_crash_one_axis_0_met`.
-/

namespace MobilityMatters.Survey.MutualVisibility.RowsCrashOneAxis.OptimalColours

/-- **The row**: with mobility faults in non-rigid ASYNC and one-axis agreement, three colours
suffice for `N ≥ 3` robots in `O(N)` epochs, and no program with at most one colour solves every
admitted start.  Whether two colours suffice is open. -/
theorem obligation_optimal_colours_crash_one_axis_discharged :
    Claims.mutual_visibility.obligation_optimal_colours_crash_one_axis_at_model :=
  ⟨CrashOneAxis.Poudel2021FaultTolerant.obligation_Poudel2021FaultTolerant_crash_one_axis_0_discharged,
    Part2.obligation_lb_DiLuna2017Mutual_crash_one_axis_0_discharged⟩

end MobilityMatters.Survey.MutualVisibility.RowsCrashOneAxis.OptimalColours
