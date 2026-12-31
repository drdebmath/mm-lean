module

public import MobilityMatters.Formalization.Bound.MutualVisibility.Crash
public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults

@[expose] public section

/-!
# Mutual visibility, "Lights, one crash, SSYNC, rigid, compass": the outstanding rows (hub task #926)

Model `model_crash` (contract: note of hub task #926, 26 Nov 2026; source audit #289).  The source
row is proved in `Rows/Crash/Aljohani2018Faults.lean` (hub task #1717).  The survey's colour
optimality row of the variant is generated as the same statement (its only conjunct is the source
row), so the same term proves it.

| source | row (bound statement `_at_model`) | Lean | status |
|---|---|---|---|
| [Aljohani2018Faults] Thm 1.1 p. 33 (3 colours, N ≥ 3, one crash, SSYNC) | `obligation_Aljohani2018Faults_crash_0` | `Crash.Aljohani2018Faults.obligation_Aljohani2018Faults_crash_0_discharged` (imported, #1717) | PROVED (existence claim, own program) |
| survey optimality of colours, `Θ(1)`: the upper half | `obligation_optimal_colours_crash` | `obligation_optimal_colours_crash_discharged` | PROVED (the source row itself) |
| survey optimality of colours: a lower half | — | — | NOT STATED (the survey records no colour lower bound; the exact minimum, at most 3, is open) |
| [Aljohani2018Faults] Algorithms 1-3 (pp. 37-43) as printed | — | — | NOT FORMALISED (the witness is the repaired program `ProgramTwo.alProgramTwo`, #6921) |

The frames match: the source's robots agree on both axes (§1 p. 33, §2), `frames = compass`.
How the model differs from the source (recorded at `model_crash`):

* weaker: a robot crashes only at a round boundary, and collisions are read over the correct robots
  only, while the source excludes every collision;
* the goal reads termination as positional stopping (`StoppedFrom`), which the source's
  termination implies.
-/

namespace MobilityMatters.Survey.MutualVisibility.CrashRemaining

open MobilityMatters.Formalization

/-- The colour optimality row of the variant (upper half, at most three colours for `N ≥ 3`):
generated as the conjunction of the single row `obligation_Aljohani2018Faults_crash_0`, i.e. the
same statement. -/
theorem obligation_optimal_colours_crash_discharged :
    Claims.mutual_visibility.obligation_optimal_colours_crash_at_model :=
  Crash.Aljohani2018Faults.obligation_Aljohani2018Faults_crash_0_discharged

end MobilityMatters.Survey.MutualVisibility.CrashRemaining
