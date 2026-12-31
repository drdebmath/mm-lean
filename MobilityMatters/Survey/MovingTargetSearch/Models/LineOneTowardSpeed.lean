module

public import MobilityMatters.Assemble.MovingTarget
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `line_one_toward_speed` of the family `moving-target-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.MovingTarget

/-- The **axes** of the variant "One robot, line, target moving toward the
origin, speed known" of the family `moving-target-search`, as the survey
records them: `direction = toward`, `domain = line`, `faults = none`,
`knowledge = speed`, `robots = one`, `speeds = equal`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 0`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
def axes_line_one_toward_speed : MTAxes where
  randomness := .deterministic
  communication := .f2f
  direction := .toward
  domain := .line
  faults := .none
  knowledge := .speed
  robots := .one
  speeds := .equal

/-- The **model** of the variant "One robot, line, target moving toward the
origin, speed known" of the family `moving-target-search`: every robot stands
on the moving target ([Coleman2022Line]), scored by the **competitive ratio**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Coleman2022Line] and their Lean reading** (hub task 284,
23 Nov 2026).

Domain and robot: one robot of speed 1 starts at the origin of the infinite
line and "it may stop and/or change direction instantaneously and at any time"
([Coleman2022Line] §1.1, p. 2): `domain := .line` (m = 2 rays),
`robots := .one` (k = 1), `Admissible` (`Assemble/MovingTarget.lean`): start
at the origin, speed at most 1 (`EqualSpeeds`).

Target: at initial distance d with "we assume that d is not smaller than the
unit distance, i.e., d ≥ 1", to the left or right of the origin, moving toward
the origin with a constant speed v (§1.1, p. 2), and on past it (the proof of
Theorem 9, X_target(t) = vt + p for all t): `WellFormed` requires 1 ≤ d and 0
≤ u, `direction := .toward`, `targetDist` = d - u t, which may be negative;
the side (`ray`) is never known. D1 (extension): the paper has v > 0, the
model admits u = 0, a static target; at u = 0 the bound (3-0)²/(1+0)² = 9 is
the classical doubling bound for a static target, which inequality (12) of
Theorem 9 gives at v = 0; the per-instance upper bound is proved in Lean by
the exact just-miss computation (`Strategies.toward_speed_zigzag_upper`),
since the passage from (6) to (7) on p. 9 claims the right-hand side of (6)
increases with d, while for 1 < a < 3 and v > 0 it decreases.

Knowledge: "NoDistance: The robot knows the target's speed v but not its
initial distance d" ([Coleman2022Line] §1.1, p. 3): `knowledge := .speed`;
`SameKnown .speed` equates u only; the robot "knows the direction the target
is moving" (§1.1, p. 2): the direction is fixed by the axes. After the robot
has met the target `CommOk` no longer constrains its trajectory; the runs
without a meeting share one path. The paper's algorithms: Algorithm 4 (Theorem
8; waiting for u ≥ 1/3, the zigzag with ratio a = 2(1-u)/(1+u) otherwise).

Goal and measure: "The search is completed as soon as the robot and target are
co-located" (§1.1, p. 2): `Captured` through the family goal `captureGoal`;
the competitive ratio, the capture time divided by d/(1+u), the time of a
robot that knows the initial position (`optTime`), read as `cost` = `T w` with
capture by `T w * optTime w` (`CapturesWithin`).

Time, communication, faults: continuous time, one robot (communication inert),
no faults, deterministic robot ([Coleman2022Line] §1.1). -/
noncomputable def model_line_one_toward_speed : Model :=
  assemble axes_line_one_toward_speed familyGoal

end MobilityMatters.Survey.MovingTargetSearch.Models
