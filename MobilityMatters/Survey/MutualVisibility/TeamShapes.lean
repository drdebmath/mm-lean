module

public import MobilityMatters.Survey.MutualVisibility.Proofs
public import MobilityMatters.Survey.MutualVisibility.Models.Crash
public import MobilityMatters.Survey.MutualVisibility.Models.Fat
public import MobilityMatters.Survey.MutualVisibility.Models.FatFsync
public import MobilityMatters.Survey.MutualVisibility.Models.FstaSsync
public import MobilityMatters.Survey.MutualVisibility.Models.Lights
public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncOneAxis
public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncTime
public import MobilityMatters.Survey.MutualVisibility.Models.LightsFsyncChirality
public import MobilityMatters.Survey.MutualVisibility.Models.LightsSsyncNonrigid
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.Lights
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.LightsAsyncTime
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.LightsAsyncOneAxis
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.FstaSsync
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.LightsSsyncNonrigid

@[expose] public section

/-! # MutualVisibility: team-from-instance models

The generated models (`Models.lean`, on `Assemble.Plane.assembleT` since 6 Nov 2026) and
these aliases use a single program for the instance's team.  The restatements in `ClaimsT`
agree definitionally with the generated obligations (the `example`s below), and so do the
Byzantine statements of rows 48–50, proved in `Proofs.lean`. -/

namespace MobilityMatters.Survey.MutualVisibility.TeamShapes

open MobilityMatters.Formalization MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-- The team-from-instance model of the variant `lights`: `Compose.composeT` of `axes_lights`,
`goal_lights` and `parts_lights`, one program uniform across teams. It is the generated
`model_lights` (checked by `rfl` below). -/
noncomputable def model_lights_T : Model := Compose.composeT axes_lights goal_lights
    parts_lights rfl
/-- The team-from-instance model of the variant `lights-ssync-nonrigid`: `Compose.composeT` of
`axes_lights_ssync_nonrigid`, `goal_lights_ssync_nonrigid` and `parts_lights_ssync_nonrigid`, one
program uniform across teams. It is the generated `model_lights_ssync_nonrigid` (checked by `rfl`
below). -/
noncomputable def model_lights_ssync_nonrigid_T : Model := Compose.composeT
    axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid parts_lights_ssync_nonrigid rfl
/-- The team-from-instance model of the variant `fsta-ssync`: `Compose.composeT` of
`axes_fsta_ssync`, `goal_fsta_ssync` and `parts_fsta_ssync`, one program uniform across teams. It is
the generated `model_fsta_ssync` (checked by `rfl` below). -/
noncomputable def model_fsta_ssync_T : Model := Compose.composeT axes_fsta_ssync goal_fsta_ssync
    parts_fsta_ssync rfl
/-- The team-from-instance model of the variant `lights-async-time`: `Compose.composeT` of
`axes_lights_async_time`, `goal_lights_async_time` and `parts_lights_async_time`, one program
uniform across teams. It is the generated `model_lights_async_time` (checked by `rfl` below). -/
noncomputable def model_lights_async_time_T : Model := Compose.composeT axes_lights_async_time
    goal_lights_async_time parts_lights_async_time rfl
/-- The team-from-instance model of the variant `lights-async-one-axis`: `Compose.composeT` of
`axes_lights_async_one_axis`, `goal_lights_async_one_axis` and `parts_lights_async_one_axis`, one
program uniform across teams. It is the generated `model_lights_async_one_axis` (checked by `rfl`
below). -/
noncomputable def model_lights_async_one_axis_T : Model := Compose.composeT
    axes_lights_async_one_axis goal_lights_async_one_axis parts_lights_async_one_axis rfl
/-- The team-from-instance model of the variant `lights-fsync-chirality`: `Compose.composeT` of
`axes_lights_fsync_chirality`, `goal_lights_fsync_chirality` and `parts_lights_fsync_chirality`, one
program uniform across teams. No row of this file reads it. -/
noncomputable def model_lights_fsync_chirality_T : Model := Compose.composeT
    axes_lights_fsync_chirality goal_lights_fsync_chirality parts_lights_fsync_chirality rfl
/-- The team-from-instance model of the variant `fat`: `Compose.composeT` of `axes_fat`, `goal_fat`
and `parts_fat`, one program uniform across teams. Unlike the generated `model_fat` it omits the
optional (contact-route) argument `some .touchAtRest` of `composeT`, so it is not claimed equal to
`model_fat`; no row of this file reads it. -/
noncomputable def model_fat_T : Model := Compose.composeT axes_fat goal_fat parts_fat rfl
/-- The team-from-instance model of the variant `fat-fsync`: `Compose.composeT` of `axes_fat_fsync`,
`goal_fat_fsync` and `parts_fat_fsync`, one program uniform across teams. No row of this file reads
it. -/
noncomputable def model_fat_fsync_T : Model := Compose.composeT axes_fat_fsync goal_fat_fsync
    parts_fat_fsync rfl
/-- The team-from-instance model of the variant `crash`: `Compose.composeT` of `axes_crash`,
`goal_crash` and `parts_crash`, one program uniform across teams. No row of this file reads it. -/
noncomputable def model_crash_T : Model := Compose.composeT axes_crash goal_crash parts_crash rfl
-- `model_crash_one_axis_T` was removed on 21 Nov 2026 (hub task 629): the variant
-- `crash-one-axis` now records `faults = mobility`, which the plane engine does not have, so it
-- has no model; no row of this file read the alias.
-- `model_crash_ssync_T` was removed with the survey batch of 18 Nov 2026: the variant
-- `crash-ssync` now records `faults = mobility`, which the plane engine does not have, so it
-- has no model; no row of this file read the alias.
/-- The team-from-instance model of the variant `byzantine`: `Compose.composeT` of `axes_byzantine`,
`goal_byzantine` and `parts_byzantine`, one program uniform across teams. It is the generated
`model_byzantine` (checked by `rfl` below); rows 48–50 are stated over it. -/
noncomputable def model_byzantine_T : Model := Compose.composeT axes_byzantine goal_byzantine
    parts_byzantine rfl

/-! Rows 48–50: the published three-robot impossibility, with the team class in the agent
slot. The eight former team-two upper witnesses (rows 1, 6, 7, 10, 14, 15, 23 and 24) do not
establish the uniform claims and remain stated only. -/

namespace ClaimsT
/-- The generated row `obligation_DiLuna2017Mutual_lights_0` restated over `model_lights_T`: some
uniform program with at most 2 colours meets the goal on every instance it admits, in finite time
(`ClaimT`). Only the statement; it equals the generated obligation by `rfl` below. -/
def obligation_DiLuna2017Mutual_lights_0 : Prop :=
  ClaimT model_lights_T .finite (Bound.atMost (fun _ => 2)) .finite .finite
/-- The generated row `obligation_DiLuna2017Mutual_lights_ssync_nonrigid_0` restated over
`model_lights_ssync_nonrigid_T`: some uniform program with at most 3 colours meets the goal on every
instance it admits, in finite time (`ClaimT`). Only the statement; it equals the generated
obligation by `rfl` below. -/
def obligation_DiLuna2017Mutual_lights_ssync_nonrigid_0 : Prop :=
  ClaimT model_lights_ssync_nonrigid_T .finite (Bound.atMost (fun _ => 3)) .finite .finite
/-- The generated row `obligation_Sharma2015Optimal_lights_ssync_nonrigid_1` restated over
`model_lights_ssync_nonrigid_T`: some uniform program with at most 2 colours meets the goal on every
instance it admits, in finite time (`ClaimT`). Only the statement; it equals the generated
obligation by `rfl` below. -/
def obligation_Sharma2015Optimal_lights_ssync_nonrigid_1 : Prop :=
  ClaimT model_lights_ssync_nonrigid_T .finite (Bound.atMost (fun _ => 2)) .finite .finite
/-- The generated row `obligation_Bhagat2019Visibility_fsta_ssync_0` restated over
`model_fsta_ssync_T`: some uniform program with at most 2 colours meets the goal on every instance
it admits, in finite time (`ClaimT`). Only the statement; it equals the generated obligation by
`rfl` below. -/
def obligation_Bhagat2019Visibility_fsta_ssync_0 : Prop :=
  ClaimT model_fsta_ssync_T .finite (Bound.atMost (fun _ => 2)) .finite .finite
/-- The generated row `obligation_DiLuna2017Mutual_lights_async_time_0` restated over
`model_lights_async_time_T`: some uniform program with at most 3 colours meets the goal on every
instance it admits, in finite time (`ClaimT`). Only the statement; it equals the generated
obligation by `rfl` below. -/
def obligation_DiLuna2017Mutual_lights_async_time_0 : Prop :=
  ClaimT model_lights_async_time_T .finite (Bound.atMost (fun _ => 3)) .finite .finite
/-- The generated row `obligation_Sharma2015Optimal_lights_async_time_1` restated over
`model_lights_async_time_T`: some uniform program with at most 2 colours meets the goal on every
instance it admits, in finite time (`ClaimT`). Only the statement; it equals the generated
obligation by `rfl` below. -/
def obligation_Sharma2015Optimal_lights_async_time_1 : Prop :=
  ClaimT model_lights_async_time_T .finite (Bound.atMost (fun _ => 2)) .finite .finite
/-- The generated row `obligation_DiLuna2017Mutual_lights_async_one_axis_0` restated over
`model_lights_async_one_axis_T`: some uniform program with at most 3 colours meets the goal on every
instance it admits, in finite time (`ClaimT`). Only the statement; it equals the generated
obligation by `rfl` below. -/
def obligation_DiLuna2017Mutual_lights_async_one_axis_0 : Prop :=
  ClaimT model_lights_async_one_axis_T .finite (Bound.atMost (fun _ => 3)) .finite .finite
/-- The generated row `obligation_Sharma2015Optimal_lights_async_one_axis_1` restated over
`model_lights_async_one_axis_T`: some uniform program with at most 2 colours meets the goal on every
instance it admits, in finite time (`ClaimT`). Only the statement; it equals the generated
obligation by `rfl` below. -/
def obligation_Sharma2015Optimal_lights_async_one_axis_1 : Prop :=
  ClaimT model_lights_async_one_axis_T .finite (Bound.atMost (fun _ => 2)) .finite .finite
end ClaimsT

/-! The restatements agree definitionally with the generated obligations. -/

example : ClaimsT.obligation_DiLuna2017Mutual_lights_0 =
    Claims.mutual_visibility.obligation_DiLuna2017Mutual_lights_0 model_lights
      model_lights_assumptions := rfl

example : ClaimsT.obligation_DiLuna2017Mutual_lights_ssync_nonrigid_0 =
    Claims.mutual_visibility.obligation_DiLuna2017Mutual_lights_ssync_nonrigid_0
      model_lights_ssync_nonrigid model_lights_ssync_nonrigid_assumptions := rfl

example : ClaimsT.obligation_Sharma2015Optimal_lights_ssync_nonrigid_1 =
    Claims.mutual_visibility.obligation_Sharma2015Optimal_lights_ssync_nonrigid_1
      model_lights_ssync_nonrigid model_lights_ssync_nonrigid_assumptions := rfl

example : ClaimsT.obligation_Bhagat2019Visibility_fsta_ssync_0 =
    Claims.mutual_visibility.obligation_Bhagat2019Visibility_fsta_ssync_0
      model_fsta_ssync model_fsta_ssync_assumptions := rfl

example : ClaimsT.obligation_DiLuna2017Mutual_lights_async_time_0 =
    Claims.mutual_visibility.obligation_DiLuna2017Mutual_lights_async_time_0
      model_lights_async_time model_lights_async_time_assumptions := rfl

example : ClaimsT.obligation_Sharma2015Optimal_lights_async_time_1 =
    Claims.mutual_visibility.obligation_Sharma2015Optimal_lights_async_time_1
      model_lights_async_time model_lights_async_time_assumptions := rfl

example : ClaimsT.obligation_DiLuna2017Mutual_lights_async_one_axis_0 =
    Claims.mutual_visibility.obligation_DiLuna2017Mutual_lights_async_one_axis_0
      model_lights_async_one_axis model_lights_async_one_axis_assumptions := rfl

example : ClaimsT.obligation_Sharma2015Optimal_lights_async_one_axis_1 =
    Claims.mutual_visibility.obligation_Sharma2015Optimal_lights_async_one_axis_1
      model_lights_async_one_axis model_lights_async_one_axis_assumptions := rfl

example : QuestionOnT model_byzantine_T (fun _ => True) (Bound.exact 3) .finite .finite .finite =
    Claims.mutual_visibility.obligation_lb_Aljohani2018Faults_byzantine_0 model_byzantine
      model_byzantine_assumptions := rfl

/-- **Rows 48–50 over `model_byzantine_T`** ([Aljohani2018Faults], one Byzantine robot): no uniform
program meets the goal on every admitted instance of exact team three; in the proof the Byzantine
robot `2` is kept at the midpoint of the other two (`QuestionOnT` with `Bound.exact 3`). This is
`Proofs.byzantine_questionT`, read over the alias; the aliases below reuse it. -/
theorem byzantine_exact_three :
    QuestionOnT model_byzantine_T (fun _ => True) (Bound.exact 3)
      .finite .finite .finite :=
  Proofs.byzantine_questionT

/-- **Row 48, the lower bound of [Aljohani2018Faults]**, over `model_byzantine_T`: the same
statement as `byzantine_exact_three`, which proves it. -/
theorem obligation_lb_Aljohani2018Faults_byzantine_0 :
    QuestionOnT model_byzantine_T (fun _ => True) (Bound.exact 3) .finite .finite .finite :=
  byzantine_exact_three
/-- **Row 49, the colour optimality row**, over `model_byzantine_T`: the same statement as
`byzantine_exact_three`, which proves it. -/
theorem obligation_optimal_colours_byzantine :
    QuestionOnT model_byzantine_T (fun _ => True) (Bound.exact 3) .finite .finite .finite :=
  byzantine_exact_three
/-- **Row 50, the time optimality row**, over `model_byzantine_T`: the same statement as
`byzantine_exact_three`, which proves it. -/
theorem obligation_optimal_time_byzantine :
    QuestionOnT model_byzantine_T (fun _ => True) (Bound.exact 3) .finite .finite .finite :=
  byzantine_exact_three

/-- **Non-vacuity of rows 48–50**: the class is inhabited, some uniform program covers an instance
of team three (`Proofs.byzantine_three_inhabitedT`). -/
theorem byzantine_three_inhabited :
    QuestionOnT.Inhabited model_byzantine_T (fun _ => True) (Bound.exact 3) :=
  Proofs.byzantine_three_inhabitedT

/-- **Non-vacuity of rows 48–50**: the goal of `model_byzantine_T` is met on a covered instance of
team two by the uniformized idle program of two robots, a degenerate witness used only to show the
goal is reachable (`Proofs.byzantine_two_metT`). -/
theorem byzantine_two_met :
    QuestionOnT.Met model_byzantine_T (fun _ => True) (Bound.exact 2) :=
  Proofs.byzantine_two_metT

end MobilityMatters.Survey.MutualVisibility.TeamShapes
