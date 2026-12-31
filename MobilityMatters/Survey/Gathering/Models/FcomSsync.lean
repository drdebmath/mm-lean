module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fcom
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Assemble.Plane.LocalUnawareLook
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `fcom_ssync` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Gathering, external light (FCOM), SSYNC,
rigid" of the family `gathering`, as the survey records them: `body = point`,
`faults = none`, `frames = chirality`, `memory = fcom`, `movement = rigid`,
`opacity = transparent`, `scheduler = ssync`, `team = three-plus`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_fcom_ssync : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .fcom
  frames := .chirality
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Gathering, external light (FCOM), SSYNC,
rigid" of the family `gathering`: all the robots meet at one point and stay
there ([Suzuki1999Formation], §2). -/
def goal_fcom_ssync : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .threePlus

/-- The **meanings of the assumptions** of the variant "Gathering, external
light (FCOM), SSYNC, rigid" of the family `gathering`: one value file per axis
of the model and the goal of the family, read with the variant's goal record
(the split of the engine by assumption, `scripts/plane_assumption_files.json`,
13 Nov 2026). -/
noncomputable def parts_fcom_ssync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fcom.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_fcom_ssync

/-- The **model** of the variant "Gathering, external light (FCOM), SSYNC,
rigid" of the family `gathering`: all the robots meet at one point and stay
there ([Suzuki1999Formation], §2).

**The assumptions of [Terai2023Gathering] and [Otaka2026TwoState] and their
Lean reading** (hub task 257, ruling of 22 Nov 2026).

[Terai2023Gathering] p.4 (b) "Algorithm 2:(3, external, SSYNC, rigid)" (Thm
6) and (c) Algorithm 3 (2 colours, local-awareness, Thm 7); §2 p.7 "we
usually use the local-unaware assumption"; Lemma 8 p.14: chirality is needed
in SSYNC. Lean: SSYNC, rigid, frames = chirality, external lights with the
preset colour, `LocalUnawareLook.composeT` (a robot does not see robots at
its own point).

[Otaka2026TwoState] Thm 2(1) p.8 (3 colours optimal) follows from Thm 1 p.7
(SSYNC, rigid, chirality, fixed frames, shared unit, n >= 2). Here frames
change every round and the unit varies, so the impossibility in this model
would be WEAKER than Thm 1 (plane engine finding: frames are similarities).
Both rows are STATED ONLY. Sanity facts are argued, not machine-checked: no
admitted-run constructor exists for the LocalUnawareLook SSYNC model.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ),
-- with the **local-unaware** programs only (task 118, 17 Nov 2026): a robot does
-- not see the robots at its own point ([Otaka2026TwoState] p. 5, Theorem 2(1);
-- [Terai2023Gathering] Algorithm 2), `Assemble/Plane/LocalUnawareLook.lean`
-- (`view_unaware_eq_erase`, `localUnaware_iff` ).
noncomputable def model_fcom_ssync : Model :=
  MobilityMatters.Assemble.Plane.LocalUnawareLook.composeT axes_fcom_ssync goal_fcom_ssync parts_fcom_ssync rfl

/-- The team belongs to the instance. -/
theorem model_fcom_ssync_teamAt (u : model_fcom_ssync.Algo) (w : model_fcom_ssync.World) :
    model_fcom_ssync.teamAt u w = model_fcom_ssync.team w := rfl

end MobilityMatters.Survey.Gathering.Models
