module

public import MobilityMatters.Assemble.MovingTarget
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `line_one_away_distance` of the family `moving-target-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.MovingTarget

/-- The **axes** of the variant "One robot, line, target moving away, $d$
known" of the family `moving-target-search`, as the survey records them:
`direction = away`, `domain = line`, `faults = none`, `knowledge = distance`,
`robots = one`, `speeds = equal`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_line_one_away_distance : MTAxes where
  randomness := .deterministic
  communication := .f2f
  direction := .away
  domain := .line
  faults := .none
  knowledge := .distance
  robots := .one
  speeds := .equal

/-- The **model** of the variant "One robot, line, target moving away, $d$
known" of the family `moving-target-search`: every robot stands on the moving
target ([Coleman2022Line]), scored by the **competitive ratio**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Coleman2022Line] and their Lean reading** (hub task 282,
23 Nov 2026).

Domain and robot: one robot of speed 1 starts at the origin of the infinite
line and "it may stop and/or change direction instantaneously and at any time"
([Coleman2022Line] §1.1, p. 2): `domain := .line` (m = 2 rays),
`robots := .one` (k = 1), `Admissible` (`Assemble/MovingTarget.lean`): start
at the origin, speed at most 1 (`EqualSpeeds`).

Target: at initial distance d with "we assume that d is not smaller than the
unit distance, i.e., d ≥ 1", to the left or right of the origin, moving away
with a constant speed v < 1 (§1.1, p. 2): `WellFormed` requires 1 ≤ d and u <
1 for an away target, `direction := .away`, `targetDist`; the side (`ray`) is
never known. D1 (extension): the paper has v > 0, the model admits u = 0, a
static target; every row of these variants still holds at u = 0 (the upper
bounds 5 and 9 of [Coleman2022Line] and [Coleman2024Linear], the lower bound
(3-0)/(1-0) = 3 of the static target with d known).

Knowledge: "NoSpeed: The robot knows the target's initial distance d, but not
its speed v" ([Coleman2022Line] §1.1, p. 3): `knowledge := .distance`;
`SameKnown .distance` equates d only, so its strategies are among those of
`.full` and the lower bound of the full-knowledge model holds a fortiori
([Coleman2022Line] Remark 13, p. 14); the robot "knows the direction the
target is moving" (§1.1, p. 2): the direction is fixed by the axes. After the
robot has met the target `CommOk` no longer constrains its trajectory; the
runs without a meeting share one path.

Goal and measure: "The search is completed as soon as the robot and target are
co-located" (§1.1, p. 2): `Captured` through the family goal `captureGoal`;
the competitive ratio, the capture time divided by d/(1-u), the time of a
robot that knows the initial position (`optTime`), read as `cost` = `T w` with
capture by `T w * optTime w` (`CapturesWithin`).

Time, communication, faults: continuous time, one robot (communication inert),
no faults, deterministic robot ([Coleman2022Line] §1.1). -/
noncomputable def model_line_one_away_distance : Model :=
  assemble axes_line_one_away_distance familyGoal

end MobilityMatters.Survey.MovingTargetSearch.Models
