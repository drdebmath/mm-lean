module

public import MobilityMatters.Assemble.MovingTarget
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `line_two_f2f_away_distance` of the family `moving-target-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.MovingTarget

/-- The **axes** of the variant "Line, two face-to-face robots, away, $d$
known" of the family `moving-target-search`, as the survey records them:
`communication = f2f`, `direction = away`, `domain = line`, `faults = none`,
`knowledge = distance`, `robots = two`, `speeds = equal`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 0`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
def axes_line_two_f2f_away_distance : MTAxes where
  randomness := .deterministic
  communication := .f2f
  direction := .away
  domain := .line
  faults := .none
  knowledge := .distance
  robots := .two
  speeds := .equal

/-- The **model** of the variant "Line, two face-to-face robots, away, $d$
known" of the family `moving-target-search`: every robot stands on the moving
target ([Coleman2022Line]), scored by the **competitive ratio**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Jawhar2026Linear] and their Lean reading** (hub task
284, 23 Nov 2026).

Domain and start: two robots start at the origin of the line
([Jawhar2026Linear] §1.1): `Admissible` (`Assemble/MovingTarget.lean`). The
target starts at distance d and moves at a constant speed u in a fixed
direction ([Jawhar2026Linear] §1.1): `targetDist`; away from the origin with u
< 1. The model also requires d ≥ 1 (`WellFormed`), which §1.1 does not state;
the rows read ratios that do not depend on the scale.

Capture: the target is captured "only when both robots are co-located with it"
([Jawhar2026Linear], abstract): `Captured`, every robot on the target at one
time. Measure: the competitive ratio, the capture time divided by d/(1-u)
(`optTime`).

Communication: the robots "exchange information only if they are co-located"
([Jawhar2026Linear] §1.1): `communication := .f2f`, `Search.FaceToFace`.

Knowledge: `knowledge := .distance`: d known, u unknown ([Jawhar2026Linear]
Algorithm 8, "Input: Target initial distance d"); `SameKnown .distance`
equates d only, so its strategies are among those of `.full` and the lower
bound (3-u)/(1-u) of Theorem 2.2 (d and u known) holds a fortiori; the
direction of the target is known in every variant ([Jawhar2025Linear] §1).
After a robot has met the target, or learned of a meeting through the
communication model, `CommOk` no longer constrains its trajectory, so it may
use the whole instance; harmless here: one meeting with the target fixes u
from the known d.

Faults: none; deterministic robots. The number of turns, which
[Jawhar2026Linear] counts, is read by no row and is not modelled. -/
noncomputable def model_line_two_f2f_away_distance : Model :=
  assemble axes_line_two_f2f_away_distance familyGoal

end MobilityMatters.Survey.MovingTargetSearch.Models
