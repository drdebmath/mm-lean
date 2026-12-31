module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fcom
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Assemble.Plane.ArbitraryLights.Compose
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `two_fcom_ssync` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Rendezvous, external light (FCOM), SSYNC" of
the family `gathering`, as the survey records them: `body = point`,
`faults = none`, `memory = fcom`, `opacity = transparent`,
`scheduler = ssync`, `team = two`, `visibility = unlimited`. The axes the
variant does not record are the defaults of the family. -/
def axes_two_fcom_ssync : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .fcom
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Rendezvous, external light (FCOM), SSYNC" of
the family `gathering`: all the robots meet at one point and stay there
([Suzuki1999Formation], §2). -/
def goal_two_fcom_ssync : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .two

/-- The **meanings of the assumptions** of the variant "Rendezvous, external
light (FCOM), SSYNC" of the family `gathering`: one value file per axis of the
model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_two_fcom_ssync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fcom.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_two_fcom_ssync

/-- The **model** of the variant "Rendezvous, external light (FCOM), SSYNC" of
the family `gathering`: all the robots meet at one point and stay there
([Suzuki1999Formation], §2).

**The assumptions of [Flocchini2016Constant], [Otaka2026TwoState] and
[Okumura2023External] and their Lean reading** (hub task 262, ruling of 22
Nov 2026).

[Flocchini2016Constant] Thm 16 p.13 (Algorithm 3 p.12): "In SSynch,
Rendezvous of two FComm robots is solvable by an algorithm in L with only
three distinct colors. This result holds even if starting from an arbitrary
color configuration, without unit distance agreement, and with non-rigid
movements". Lean reading: arbitrary initial colours (`PlaneArbitraryLights`,
the instance chooses every robot's colour), unit `variable` (the scale may
change at every Look), `.nonRigid 1`, SSYNC. FAITHFUL; the row
`obligation_Flocchini2016Constant_two_fcom_ssync_0`
(Claims/Gathering/TwoFcomSsync.lean l.30) is PROVED
(`TwoFcomSolves.obligation_Flocchini2016Constant_two_fcom_ssync_0_discharged`,
Survey/Gathering/TwoRobotNormalised.lean l.1066).

Class L: the survey's qualifier "class L" is not in that row; it is proved
separately (`TwoRobotNormalised.fcomUniform_classL`, `classL_met` ). The
Lean `ClassL` constrains the destination only (`own + lam col • (p - own)`,
`lam` a function of the observed colour) and leaves the new colour free, so
it is LARGER than the source's class, where the next colour is also a
function of the observed colour only ([Okumura2023External] §2.2).

Lower bounds: [Otaka2026TwoState] Thm 1 p.7 (FCOM or FSTA, SSYNC, "rigid
movement, consistent chirality, and a shared unit", two colours impossible
for any n ≥ 2) and [Okumura2023External] Theorem 8 (arXiv v1, p.11; Theorem
10 in the OPODIS 2018 version, p.24:10): "In any Rendezvous L-algorithm with
external-light, robots must have three colors in SSYNC and Rigid". Both rows
(l.45, l.64) are PROVED uniformly
(`obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_discharged`,
`obligation_lb_Okumura2023External_two_fcom_ssync_1_discharged`,
`row38_classL` ), and the colours optimality (l.68) by
`obligation_optimal_colours_two_fcom_ssync_discharged`. They are WEAKER than
the sources: no chirality, frames and scale change, non-rigid moves; the
survey precondition "holds even with rigid moves, chirality and a common
unit" is not stated. The same-colour start of Otaka's proof is admitted
(arbitrary colours).

Frames: per-round similarities (`frames = none`: rotation, reflection,
origin and scale chosen at every Look). [Flocchini2016Constant] §2,
[Otaka2026TwoState] §2 p.4 ("fixed disorientation") and
[Okumura2023External] §2.1 fix each robot's frame, so the per-round
adversary is stronger than all three sources (plane engine finding: frames
are similarities). Time is not analysed (time optimality `unknown`, no
declaration).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model
-- `PlaneArbitraryLights.assembleT axes_two_fcom_ssync goal_two_fcom_ssync` of
-- the old engine, by `rfl` (`Assemble/Plane/ArbitraryLights/SplitCheck.lean`).
noncomputable def model_two_fcom_ssync : Model :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.composeT axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync

/-- The variant's sources assume **arbitrary initial colours**, so its model
is composed and definitionally equal to `PlaneArbitraryLights.assembleT` (the
instance carries a colour for every robot). The model with the colours the
program chooses is kept here for the transfers
(`PlaneArbitraryLights.questionOnT_of_old`). -/
-- Composed from the files of the variant's own assumptions; it is the model
-- `assembleT axes_two_fcom_ssync goal_two_fcom_ssync` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_two_fcom_ssync_program_lights : Model :=
  Assemble.Plane.Compose.composeT axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync rfl

/-- The team belongs to the instance. -/
theorem model_two_fcom_ssync_teamAt (u : model_two_fcom_ssync.Algo) (w : model_two_fcom_ssync.World) :
    model_two_fcom_ssync.teamAt u w = model_two_fcom_ssync.team w := rfl

end MobilityMatters.Survey.Gathering.Models
