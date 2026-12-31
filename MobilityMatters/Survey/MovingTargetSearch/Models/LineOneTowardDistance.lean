module

public import MobilityMatters.Assemble.MovingTarget
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `line_one_toward_distance` of the family `moving-target-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.MovingTarget

/-- The **axes** of the variant "One robot, line, target moving toward the
origin, $d$ known" of the family `moving-target-search`, as the survey records
them: `direction = toward`, `domain = line`, `faults = none`,
`knowledge = distance`, `robots = one`, `speeds = equal`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 0`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
def axes_line_one_toward_distance : MTAxes where
  randomness := .deterministic
  communication := .f2f
  direction := .toward
  domain := .line
  faults := .none
  knowledge := .distance
  robots := .one
  speeds := .equal

/-- The **model** of the variant "One robot, line, target moving toward the
origin, $d$ known" of the family `moving-target-search`: every robot stands on
the moving target ([Coleman2022Line]), scored by the **competitive ratio**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over. -/
noncomputable def model_line_one_toward_distance : Model :=
  assemble axes_line_one_toward_distance familyGoal

end MobilityMatters.Survey.MovingTargetSearch.Models
