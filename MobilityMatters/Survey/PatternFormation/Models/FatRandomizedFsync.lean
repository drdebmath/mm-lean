module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Randomized
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `fat_randomized_fsync` of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Fat robots with lights, FSYNC, randomized, no
agreement" of the family `pattern-formation`, as the survey records them:
`algorithm = randomized`, `body = fat`, `faults = none`, `memory = lights`,
`movement = rigid`, `scheduler = fsync`, `visibility = unlimited`. The axes
the variant does not record are the defaults of the family. The **unit of
distance** of the frames is `known` (`PlaneUnit`; not an assumption the survey
records, routed from the source): [Alsaedi2025Pattern] §2 p.3: "implicitly
agree on the notion of unit length"; rescaled to radius units. -/
def axes_fat_randomized_fsync : PlaneAxes where
  body := .fat
  scheduler := .fsync
  memory := .lights
  frames := .none
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .randomized
  ids := .anonymous
  faultBudget := 0
  fatBoundarySight := true
  unit := .known
  recorded := ["body"]

/-- The **goal** of the variant "Fat robots with lights, FSYNC, randomized, no
agreement" of the family `pattern-formation`: the fat robots (unit discs)
never overlap, and they stop at a configuration similar to the pattern of the
instance, a set of distinct points (`GoalFat`). -/
def goal_fat_randomized_fsync : PlaneGoal where
  family := .patternFormation
  reading := .fat
  measure := .rounds
  team := .any
  patternSet := true

/-- The **meanings of the assumptions** of the variant "Fat robots with
lights, FSYNC, randomized, no agreement" of the family `pattern-formation`:
one value file per axis of the model and the goal of the family, read with the
variant's goal record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_fat_randomized_fsync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat.boundaryMeaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Randomized.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goal_fat_randomized_fsync

/-- The **model** of the variant "Fat robots with lights, FSYNC, randomized,
no agreement" of the family `pattern-formation`: the fat robots (unit discs)
never overlap, and they stop at a configuration similar to the pattern of the
instance, a set of distinct points (`GoalFat`).

**The model of [Alsaedi2025Pattern] (Thms 11, 16, 20, 21) and its reading
here** (hub task 306).

* n >= 1 non-transparent unit-diameter discs, n unknown, no orientation
  agreement, FSYNC, rigid moves, lights off at start (§2, arXiv 2306.14440v2
  pp.3-4); "since all the robots are of unit size, they implicitly agree on
  the notion of unit length" (p.3): the unit is routed by hub task 718;
* randomness: leader election is randomized (§3.2 p.5: "electing a leader is
  not possible using a deterministic algorithm in an anonymous distributed
  system"), and the results hold "with probability at least 1 − n^−q" (Thms
  20, 21 p.14). The engine's randomness is an adversarial tape fixed at the
  start (`Assemble/Plane/Core.lean`, PE-random-tape), so the variant's
  result row is **NOT STATED** (hub task 306; a consumer of the coin-run
  engine follow-up of hub task 308);
* local frames are re-chosen by the engine at every activation (engine
  finding PE-frames-per-activation, hub task 1407); the source does not
  state that they persist (hub task 305 F6 wording);
* the goal: P formed up to scaling, rotation, translation and reflection,
  without collisions: `GoalFat`, `patternSet`.
* Alsaedi §2 pp.3–4 gives an unobstructed boundary segment. Look uses that
  route. The inequality d(ri,rj) ≥ 1 at all times allows touching in
  diameter units, while the source also calls a shared bounding-circle point
  a collision. The model reads the inequality, with the tension unresolved.
* The swept contact rule is stronger than common-progress FSYNC motion. The
  randomized result remains NOT STATED.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_fat_randomized_fsync goal_fat_randomized_fsync`
-- of the old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_fat_randomized_fsync : Model :=
  Assemble.Plane.Compose.composeT axes_fat_randomized_fsync goal_fat_randomized_fsync parts_fat_randomized_fsync rfl (some .touchAllowed)

/-- The team belongs to the instance. -/
theorem model_fat_randomized_fsync_teamAt (u : model_fat_randomized_fsync.Algo) (w : model_fat_randomized_fsync.World) :
    model_fat_randomized_fsync.teamAt u w = model_fat_randomized_fsync.team w := rfl

end MobilityMatters.Survey.PatternFormation.Models
