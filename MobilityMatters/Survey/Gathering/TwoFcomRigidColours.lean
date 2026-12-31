module

public import MobilityMatters.Survey.Gathering.FcomSixAsyncSolves

@[expose] public section

/-!
# `gathering/two-fcom-rigid`: the colour optimality row

The survey records the colours of the variant "Rendezvous, external light (FCOM), ASYNC, rigid"
as tight with the note "Θ(1) colours; the exact number is between 3 and 6".  The generated
statement `Claims.gathering.obligation_optimal_colours_two_fcom_rigid` (hub task 36, 14 Nov 2026)
is the conjunction of the two rows of the variant that carry the two ends of the interval.  Both
are proved elsewhere for the generated model `model_two_fcom_rigid`; this file only puts them
together.  There is no new mathematics here.

| source | Lean name | status |
|---|---|---|
| survey optimality (colours, tight): between 3 and 6 | `obligation_optimal_colours_two_fcom_rigid_discharged` | PROVED: the conjunction of the two rows below |
| [Masuzawa2026Disorientation], Theorem 10, p. 14: six colours suffice | `FcomSixAsync.obligation_Masuzawa2026Disorientation_two_fcom_rigid_1_discharged` (`FcomSixAsyncSolves.lean`) | PROVED there |
| [Otaka2026TwoState], Theorem 1, p. 7: two colours do not suffice | `TwoRobotMirror.obligation_lb_Otaka2026TwoState_two_fcom_rigid_0_discharged` (`TwoRobotMirror.lean`) | PROVED there |

**Not stated, not proved:** the exact minimum (3, 4, 5 or 6 colours), which the survey records
as open (`open_two_fcom_rigid_gathering_0`).  The interval comes from the two source results,
not from a counting argument.
-/

namespace MobilityMatters.Survey.Gathering.FcomSixAsync

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- **Row 90** (`obligation_optimal_colours_two_fcom_rigid`): in the generated model of
`two-fcom-rigid`, six colours suffice ([Masuzawa2026Disorientation], Theorem 10) and two do not
([Otaka2026TwoState], Theorem 1): the survey's "between 3 and 6". -/
theorem obligation_optimal_colours_two_fcom_rigid_discharged :
    Claims.gathering.obligation_optimal_colours_two_fcom_rigid model_two_fcom_rigid
      model_two_fcom_rigid_assumptions :=
  ⟨obligation_Masuzawa2026Disorientation_two_fcom_rigid_1_discharged,
    TwoRobotMirror.obligation_lb_Otaka2026TwoState_two_fcom_rigid_0_discharged⟩

end MobilityMatters.Survey.Gathering.FcomSixAsync
