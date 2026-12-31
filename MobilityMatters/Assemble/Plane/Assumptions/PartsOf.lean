module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.KAsync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fsta
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fcom
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Weak
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Byzantine
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Mobility
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Randomized
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Homonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Scattering.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Convergence.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Family.UniversalPatternFormation.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Family.CircleFormation.Goal

@[expose] public section

/-! # The parts of an axes record

The maps from the values of the axes to their meanings, and `partsOf`, read no definition of the
legacy assembler. They were defined in `Assemble/Plane/SplitCheck.lean`; task 90 (16 Nov 2026) moved
them verbatim, first to `ComposeFacts.lean` and then here, under the assumption library, keeping
their names (`SplitCheck.partsOf`, `SplitCheck.bodyOf`, …). So a statement about an arbitrary axes
record can be read at `compose axes goal (partsOf axes goal)` without the legacy engine.
`SplitCheck.lean` keeps every check that compares them with the legacy readings (`readings_eq`,
`assemble_eq_compose`, `assembleT_eq_composeT`, the `*Of_*` lemmas). -/

namespace MobilityMatters.Assemble.Plane.SplitCheck

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Assemble.Plane.Compose

noncomputable section

/-! ## The meaning of each value -/

/-- The body of a value. -/
def bodyOf : PlaneBody → Model.Body.Meaning
  | .point => Model.Body.Point.meaning
  | .fat => Model.Body.Fat.meaning

/-- The scheduler of a value. -/
def schedulerOf : PlaneScheduler → Model.Scheduler.Meaning
  | .fsync => Model.Scheduler.Fsync.meaning
  | .ssync => Model.Scheduler.Ssync.meaning
  | .sequential => Model.Scheduler.Sequential.meaning
  | .async => Model.Scheduler.Async.meaning
  | .kAsync k => Model.Scheduler.KAsync.meaning k

/-- The memory of a value. -/
def memoryOf : PlaneMemory → Model.Memory.Meaning
  | .oblivious => Model.Memory.Oblivious.meaning
  | .fsta => Model.Memory.Fsta.meaning
  | .fcom => Model.Memory.Fcom.meaning
  | .lights => Model.Memory.Lights.meaning

/-- The frames of a value. -/
def framesOf : PlaneFrames → Model.Frames.Meaning
  | .none => Model.Frames.None.meaning
  | .chirality => Model.Frames.Chirality.meaning
  | .oneAxis => Model.Frames.OneAxis.meaning
  | .compass => Model.Frames.Compass.meaning

/-- The movement of a value. -/
def movementOf : PlaneMovement → Model.Movement.Meaning
  | .rigid => Model.Movement.Rigid.meaning
  | .nonRigid δ => Model.Movement.NonRigid.meaning δ

/-- The multiplicity detection of a value. -/
def multiplicityOf : PlaneMultiplicity → Model.Multiplicity.Meaning
  | .none => Model.Multiplicity.None.meaning
  | .weak => Model.Multiplicity.Weak.meaning
  | .strong => Model.Multiplicity.Strong.meaning

/-- The visibility of a value. -/
def visibilityOf : PlaneVisibility → Model.Visibility.Meaning
  | .unlimited => Model.Visibility.Unlimited.meaning
  | .limited V => Model.Visibility.Limited.meaning V

/-- The opacity of a value. -/
def opacityOf : PlaneOpacity → Model.Opacity.Meaning
  | .transparent => Model.Opacity.Transparent.meaning
  | .opaque => Model.Opacity.Opaque.meaning

/-- The faults of a value. -/
def faultsOf : PlaneFaults → Model.Faults.Meaning
  | .none => Model.Faults.None.meaning
  | .crash => Model.Faults.Crash.meaning
  | .byzantine => Model.Faults.Byzantine.meaning
  | .mobility => Model.Faults.Mobility.meaning

/-- The randomness of a value. -/
def algorithmOf : PlaneRandomness → Model.Algorithm.Meaning
  | .deterministic => Model.Algorithm.Deterministic.meaning
  | .randomized => Model.Algorithm.Randomized.meaning

/-- The identifiers of a value. -/
def idsOf : PlaneIds → Model.Ids.Meaning
  | .anonymous => Model.Ids.Anonymous.meaning
  | .homonymous ℓ => Model.Ids.Homonymous.meaning ℓ
  | .unique => Model.Ids.Unique.meaning

/-- The goal of a goal record: the goal file of its family. -/
def goalOf (goal : PlaneGoal) : Family.Goal.Meaning :=
  match goal.family with
  | .gathering => Family.Gathering.Goal.meaning goal
  | .patternFormation => Family.PatternFormation.Goal.meaning goal
  | .mutualVisibility => Family.MutualVisibility.Goal.meaning goal
  | .uniformCircle => Family.UniformCircleFormation.Goal.meaning goal
  | .scattering => Family.Scattering.Goal.meaning goal
  | .kGrouping => Family.KGrouping.Goal.meaning goal
  | .convergence => Family.Convergence.Goal.meaning goal
  | .universalPatternFormation => Family.UniversalPatternFormation.Goal.meaning goal
  | .circleFormation => Family.CircleFormation.Goal.meaning goal

/-- The **parts of an axes record and a goal**. -/
def partsOf (axes : PlaneAxes) (goal : PlaneGoal) : Parts where
  body := { bodyOf axes.body with sight := fun c i j => axes.sight c i j }
  scheduler := schedulerOf axes.scheduler
  memory := memoryOf axes.memory
  frames := framesOf axes.frames
  movement := movementOf axes.movement
  multiplicity := multiplicityOf axes.multiplicity
  visibility := visibilityOf axes.visibility
  opacity := opacityOf axes.opacity
  faults := faultsOf axes.faults
  algorithm := algorithmOf axes.algorithm
  ids := idsOf axes.ids
  goal := goalOf goal

theorem memoryOf_access (m : PlaneMemory) : (memoryOf m).access = m.access := by cases m <;> rfl

/-- The goal of a gathering goal record is the goal file of the family `gathering`. -/
theorem goalOf_gathering {goal : PlaneGoal} (hg : goal.family = .gathering) :
    goalOf goal = Family.Gathering.Goal.meaning goal := by
  unfold goalOf; rw [hg]

/-- The goal of a pattern-formation goal record is the goal file of the family. -/
theorem goalOf_patternFormation {goal : PlaneGoal} (hg : goal.family = .patternFormation) :
    goalOf goal = Family.PatternFormation.Goal.meaning goal := by
  unfold goalOf; rw [hg]

/-- The goal of a mutual-visibility goal record is the goal file of the family. -/
theorem goalOf_mutualVisibility {goal : PlaneGoal} (hg : goal.family = .mutualVisibility) :
    goalOf goal = Family.MutualVisibility.Goal.meaning goal := by
  unfold goalOf; rw [hg]

/-- The goal of a uniform-circle goal record is the goal file of the family. -/
theorem goalOf_uniformCircle {goal : PlaneGoal} (hg : goal.family = .uniformCircle) :
    goalOf goal = Family.UniformCircleFormation.Goal.meaning goal := by
  unfold goalOf; rw [hg]

/-- The goal of a k-grouping goal record is the goal file of the family (hub task 122). -/
theorem goalOf_kGrouping {goal : PlaneGoal} (hg : goal.family = .kGrouping) :
    goalOf goal = Family.KGrouping.Goal.meaning goal := by
  unfold goalOf; rw [hg]

/-- The goal of a convergence goal record is the goal file of the family (hub task 123). -/
theorem goalOf_convergence {goal : PlaneGoal} (hg : goal.family = .convergence) :
    goalOf goal = Family.Convergence.Goal.meaning goal := by
  unfold goalOf; rw [hg]

/-- The goal of a universal-pattern-formation goal record is the goal file of the family (hub task 716). -/
theorem goalOf_universalPatternFormation {goal : PlaneGoal} (hg : goal.family = .universalPatternFormation) :
    goalOf goal = Family.UniversalPatternFormation.Goal.meaning goal := by
  unfold goalOf; rw [hg]

/-- The goal of a circle-formation goal record is the goal file of the family (hub task 352). -/
theorem goalOf_circleFormation {goal : PlaneGoal} (hg : goal.family = .circleFormation) :
    goalOf goal = Family.CircleFormation.Goal.meaning goal := by
  unfold goalOf; rw [hg]

/-- Every scheduler value but `kAsync` sets no event-run constraint (hub task 368). -/
theorem schedulerOf_eventRun {s : PlaneScheduler} (hs : s.boundedAsync = false) :
    (schedulerOf s).eventRun = none := by
  cases s with
  | kAsync k => exact absurd hs (by simp [PlaneScheduler.boundedAsync])
  | _ => rfl

/-- The faults of the value `none` are the no-fault meaning. -/
theorem faultsOf_none {f : PlaneFaults} (hf : f = .none) : faultsOf f =
    Model.Faults.None.meaning := by
  rw [hf]; rfl

end

end MobilityMatters.Assemble.Plane.SplitCheck
