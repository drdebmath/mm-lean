module

public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskTwoF2f
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fPursuit
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fCzyzowicz2014Plan
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fCzyzowicz2020Plan
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fBrandt2017Plan
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fDisser2019Plan
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fUnvisitedHexagon
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fHexagonLower

@[expose] public section

/-!
# Two face-to-face robots evacuating a disk

The generated model has two labelled robots starting at the centre of the unit disk,
unit speed, a single unknown exit on the boundary, and no faults. Every robot must
visit the exit by the strategy's absolute deadline (audit #223, EF2). The one-hop
face-to-face rule (SE-f2f-hop) suffices because the finder meets the other robot
directly. Face-to-face is the family default and interior detours are allowed.

| Source | Lean name | Status |
|---|---|---|
| Czyzowicz2014Evacuating, Algorithm A1 and Theorem 1, PDF pp. 4–5 | `obligation_Czyzowicz2014Evacuating_disk_two_f2f_0` | PROVED |
| Czyzowicz2020FaceToFace, Algorithm C and Theorem 2.8, PDF pp. 11–14 | `obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1` | PROVED |
| Brandt2017Collaboration, Algorithm A and Corollary 3.6, PDF pp. 13–21 | `obligation_Brandt2017Collaboration_disk_two_f2f_2` | PROVED |
| Disser2019Second, Algorithm A and §4, PDF pp. 7–13 | `obligation_Disser2019Second_disk_two_f2f_3` | PROVED |
| Czyzowicz2020FaceToFace, Theorems 3.1 and 3.3, PDF pp. 15–17 | `obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0` | PROVED |

The four upper rows use the generated deadlines rounded upward as recorded in audit #223.
Each relies on its source's baseline geometry and a common certified discovery,
face-to-face meeting, and return protocol.

**Declared deviation (coordinator's ruling on #434).** In the common protocol
(`upper_of_meeting_plan`, `Lemmas/DiskTwoF2fPursuit.lean`) the finder of the exit at time `s`
picks up its partner at the fixed time `(T + s) / 2`, where it intercepts the partner on its
baseline, and not at the sources' earliest interception. This is a valid strategy of the model
that meets each audited rounded deadline; it is not the sources' exact cost function, so the
rows prove the deadlines, not the sources' evacuation-time formulas. The lower row uses the exact bound
`3 + π/6 + √3` from the unvisited-hexagon adversary.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskTwoF2f

open Models DiskTwoF2f

/-- Row for Czyzowicz2014Evacuating (Algorithm A1, Theorem 1): in the two-robot face-to-face disk model with no faults, the generated rounded evacuation deadline is met. Proved from the source's meeting plan `c14_meeting_plan` through the common protocol `upper_of_meeting_plan`. -/
theorem obligation_Czyzowicz2014Evacuating_disk_two_f2f_0 :
    Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_two_f2f_0
      model_disk_two_f2f model_disk_two_f2f_assumptions :=
  upper_of_meeting_plan (Classical.choice c14_meeting_plan)

/-- Row for Czyzowicz2020FaceToFace (Algorithm C, Theorem 2.8): the generated rounded evacuation deadline holds in the two-robot face-to-face disk model. Proved from `c20_meeting_plan` through `upper_of_meeting_plan`. -/
theorem obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1 :
    Claims.evacuation.obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1
      model_disk_two_f2f model_disk_two_f2f_assumptions :=
  upper_of_meeting_plan (Classical.choice c20_meeting_plan)

/-- Row for Brandt2017Collaboration (Algorithm A, Corollary 3.6): the generated rounded evacuation deadline holds in the two-robot face-to-face disk model. Proved from `b17_meeting_plan` through `upper_of_meeting_plan`. -/
theorem obligation_Brandt2017Collaboration_disk_two_f2f_2 :
    Claims.evacuation.obligation_Brandt2017Collaboration_disk_two_f2f_2
      model_disk_two_f2f model_disk_two_f2f_assumptions :=
  upper_of_meeting_plan (Classical.choice b17_meeting_plan)

/-- Row for Disser2019Second (Algorithm A, Section 4): the generated rounded evacuation deadline holds in the two-robot face-to-face disk model. Proved from `ds19_meeting_plan` through `upper_of_meeting_plan`. -/
theorem obligation_Disser2019Second_disk_two_f2f_3 :
    Claims.evacuation.obligation_Disser2019Second_disk_two_f2f_3
      model_disk_two_f2f model_disk_two_f2f_assumptions :=
  upper_of_meeting_plan (Classical.choice ds19_meeting_plan)

/-- Lower-bound row for Czyzowicz2020FaceToFace (Theorems 3.1 and 3.3): in the two-robot face-to-face disk model, no strategy guarantees evacuation below the recorded bound `3 + π/6 + √3`. Proved from the unvisited-hexagon adversary `unvisited_hexagon` through `lower_of_unvisited_hexagon`. -/
theorem obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0
      model_disk_two_f2f model_disk_two_f2f_assumptions :=
  lower_of_unvisited_hexagon unvisited_hexagon

end MobilityMatters.Survey.Evacuation.RowsDiskTwoF2f
