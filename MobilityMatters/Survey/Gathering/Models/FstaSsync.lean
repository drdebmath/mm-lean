module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fsta
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `fsta_ssync` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Gathering, internal light (FSTA), SSYNC,
non-rigid" of the family `gathering`, as the survey records them:
`body = point`, `faults = none`, `frames = chirality`, `memory = fsta`,
`opacity = transparent`, `scheduler = ssync`, `team = three-plus`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. The **unit of distance** of the frames is `known`
(`PlaneUnit`; not an assumption the survey records, routed from the source):
[Terai2023Gathering] p.4-5: "2 colors if robots know the minimum distance δ of
movement in non-rigid and if initial configurations of robots satisfy some
condition called 2δ-distant" (Table 2 p.5 "2(+δ)"); [Otaka2026TwoState] p.3:
"Non-Rigid(+δ=) is the same as Non-Rigid, except that now δx is the same for
all robots and known to them. In the following, we assume Non-Rigid(+δ=)". -/
def axes_fsta_ssync : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .fsta
  frames := .chirality
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .known

/-- The **goal** of the variant "Gathering, internal light (FSTA), SSYNC,
non-rigid" of the family `gathering`: all the robots meet at one point and
stay there ([Suzuki1999Formation], §2). -/
def goal_fsta_ssync : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .threePlus

/-- The **meanings of the assumptions** of the variant "Gathering, internal
light (FSTA), SSYNC, non-rigid" of the family `gathering`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_fsta_ssync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fsta.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_fsta_ssync

/-- The **model** of the variant "Gathering, internal light (FSTA), SSYNC,
non-rigid" of the family `gathering`: all the robots meet at one point and
stay there ([Suzuki1999Formation], §2).

**The assumptions of [Terai2023Gathering] and [Otaka2026TwoState] and their
Lean reading** (hub task 258, ruling of 22 Nov 2026).

* FSTA (internal light), 2 colours, all robots start with colour A (preset
  light): `memory = fsta`;
* SSYNC, non-rigid with δ known (Terai "non-rigid with δ", Otaka
  "Non-Rigid(+δ=)" p.3): `movement = nonRigid 1`, `unit = known`
  (PLANE_UNIT_ROUTING), so δ = 1 in the global unit;
* chirality (Terai Lemma 8 p.14, Otaka Thm 3 p.14): `frames = chirality`,
  frames still drawn per round (plane finding: frames are similarities);
* set view (no multiplicity): `multiplicity = none`;
* starts: the model admits every start (PE1); the result rows are stated on
  their source classes (Terai Thm 8 p.33: D-distant, D <= 2δ; Otaka Thm 3
  p.14: not one of the two excluded configurations, for every agreed d < 4δ,
  ε < d), because the lower bound of the variant (Otaka Thm 1 p.7) is over
  every start.

Sanity facts are argued, not machine-checked: the idle program solves a
co-located start; it never gathers two distinct points under a fair SSYNC
run.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_fsta_ssync goal_fsta_ssync` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_fsta_ssync : Model :=
  Assemble.Plane.Compose.composeT axes_fsta_ssync goal_fsta_ssync parts_fsta_ssync rfl

/-- The team belongs to the instance. -/
theorem model_fsta_ssync_teamAt (u : model_fsta_ssync.Algo) (w : model_fsta_ssync.World) :
    model_fsta_ssync.teamAt u w = model_fsta_ssync.team w := rfl

end MobilityMatters.Survey.Gathering.Models
