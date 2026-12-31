module

public import MobilityMatters.Survey.Gathering.LightsAsyncSolves
public import MobilityMatters.Survey.Gathering.HeribanImpliesFewerColours

@[expose] public section

/-! The ASYNC upper bounds restricted to team three, **superseded on 11 Nov 2026**: the
assembler's ASYNC runs are event runs, and the three-colour solver is a round proof.  The rows
(60, 61) are STATED ONLY; the old theorems are kept for the atomic-round reading of ASYNC
(`{ axes_lights_async with atomicAsync := true }`). -/
namespace MobilityMatters.Survey.Gathering.LightsAsyncTeamThreeRows

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose (composeT)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf memoryOf_access)

/-- Row 61 restricted to three robots, under atomic rounds (superseded 11 Nov 2026). -/
theorem Nakai_team_three_ssync :
    ClaimT (composeT { axes_lights_async with atomicAsync := true } goal_lights_async (partsOf {
        axes_lights_async with atomicAsync := true } goal_lights_async) (memoryOf_access _))
        (Bound.exact 3)
      (Bound.atMost (fun _ => 3)) .finite .finite :=
  LightsAsyncSolves.three_robot_claim_ssync

/-- Row 60 restricted to three robots, with the looser palette bound, under atomic rounds
(superseded 11 Nov 2026). -/
theorem Terai_team_three_ssync :
    ClaimT (composeT { axes_lights_async with atomicAsync := true } goal_lights_async (partsOf {
        axes_lights_async with atomicAsync := true } goal_lights_async) (memoryOf_access _))
        (Bound.exact 3)
      (Bound.atMost (fun _ => 10)) .finite .finite :=
  HeribanTwoLights.claimT_colours_mono (fun _ => by norm_num) Nakai_team_three_ssync

end MobilityMatters.Survey.Gathering.LightsAsyncTeamThreeRows
