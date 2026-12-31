module

public import MobilityMatters.Assemble.MovingTarget
public import MobilityMatters.Formalization.Claims.MovingTargetSearch
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Common
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwayFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneTowardFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneTowardSpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fAwayFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fTowardFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fTowardSpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrTowardSpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoF2fAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoF2fAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoF2fAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoSrAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoSrAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoSrAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneAwayFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneTowardFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneTowardSpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fAwayFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fTowardFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fTowardSpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrTowardSpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoF2fAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoF2fAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoF2fAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoSrAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoSrAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoSrAwayNone

@[expose] public section


/-!
# The models of the variants of the family `moving-target-search`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.moving_target_search.assumptions_<variant>`).

The goal of the family is every robot stands on the moving target
([Coleman2022Line]), scored by the **competitive ratio**. The assembler of the
model `MobilityMatters.Assemble.MovingTarget` reads it from
`MobilityMatters/Assemble/MovingTarget.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `line-one-away-speed` | `model_line_one_away_speed` |
| `line-one-away-full` | `model_line_one_away_full` |
| `line-one-toward-full` | `model_line_one_toward_full` |
| `line-one-toward-speed` | `model_line_one_toward_speed` |
| `line-one-away-distance` | `model_line_one_away_distance` |
| `line-one-toward-distance` | `model_line_one_toward_distance` |
| `line-one-away-none` | `model_line_one_away_none` |
| `line-one-toward-none` | `model_line_one_toward_none` |
| `line-two-f2f-away-full` | `model_line_two_f2f_away_full` |
| `line-two-f2f-toward-full` | `model_line_two_f2f_toward_full` |
| `line-two-f2f-away-speed` | `model_line_two_f2f_away_speed` |
| `line-two-f2f-toward-speed` | `model_line_two_f2f_toward_speed` |
| `line-two-f2f-away-distance` | `model_line_two_f2f_away_distance` |
| `line-two-f2f-toward-distance` | `model_line_two_f2f_toward_distance` |
| `line-two-f2f-away-none` | `model_line_two_f2f_away_none` |
| `line-two-f2f-toward-none` | `model_line_two_f2f_toward_none` |
| `line-two-sr-away-speed` | `model_line_two_sr_away_speed` |
| `line-two-sr-toward-speed` | `model_line_two_sr_toward_speed` |
| `line-two-sr-away-distance` | `model_line_two_sr_away_distance` |
| `line-two-sr-toward-distance` | `model_line_two_sr_toward_distance` |
| `line-two-sr-away-none` | `model_line_two_sr_away_none` |
| `line-two-sr-toward-none` | `model_line_two_sr_toward_none` |
| `rays-two-f2f-away-speed` | `model_rays_two_f2f_away_speed` |
| `rays-two-f2f-away-distance` | `model_rays_two_f2f_away_distance` |
| `rays-two-f2f-away-none` | `model_rays_two_f2f_away_none` |
| `rays-two-sr-away-speed` | `model_rays_two_sr_away_speed` |
| `rays-two-sr-away-distance` | `model_rays_two_sr_away_distance` |
| `rays-two-sr-away-none` | `model_rays_two_sr_away_none` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.MovingTargetSearch.Models

end MobilityMatters.Survey.MovingTargetSearch.Models
