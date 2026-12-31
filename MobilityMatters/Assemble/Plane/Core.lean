module

public import MobilityMatters.Assemble.Plane.Fat
public import MobilityMatters.Plane.LCM
public import MobilityMatters.Assemble.Plane.Sight
public import MobilityMatters.Plane.Frames
public import MobilityMatters.Common.Async
public import MobilityMatters.Common.Faults
public import MobilityMatters.Common.Frames
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Multiplicity
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Survey.Gathering.Goal
public import MobilityMatters.Survey.PatternFormation.Goal
public import MobilityMatters.Survey.MutualVisibility.Goal
public import MobilityMatters.Survey.UniformCircleFormation.Goal
public import MobilityMatters.Survey.Scattering.Goal

@[expose] public section

/-!
# The core of the model "robots in the plane" (13 Nov 2026)

The part of `Assemble/Plane.lean` that every variant shares, **moved verbatim** (full names
kept) by the split of the plane engine by assumption (`ownscratch/assumption-split-plane/`):
the value types of the eleven axes and their ids, the unit of distance, the axes record, the
family and goal records, the team, the assumptions of a variant (`axesToAssumptions`), the
instances, and the **type layer**: the state, the light and the view of a program, the programs
(`PlaneAlgo`, `PlaneProgram`), the sight and the *Look*–*Move* system (`PlaneAlgo.system`), the
runs (`PlaneRun`), the initial configuration, and the asynchronous constraint on round runs
(`PlaneAsync.holdsRun`).

**Why the type layer is here.**  The type of a program is indexed by the whole axes record (its
state reads the memory, its view the multiplicity and the memory), and the system reads the
opacity, the body, the visibility, the multiplicity, the memory and the movement **jointly**: the
opacity chooses the *Look* (`planeLightSystem` or `sightLook` with the sight of the body), the
other axes are its parameters.  These are type-level readings: composing them from per-value
files would change the types every proof works in.  The value meanings that are *propositions*
(the body's start condition, the scheduler's round predicate, the frames group, the faults and
their budget, the randomness constraint, the goal) are in the assumption files
`Assemble/Plane/Assumptions/…`, composed by `Assemble/Plane/Compose.lean`.
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane

noncomputable section

variable {n : ℕ}

/-! ## The axes of the model

The value of each axis is an inductive type whose constructors carry the id
the survey records for that value (`data/models/mobile-robots-in-the-plane.json`).
The value names a component of `MobilityMatters.Common` or of
`MobilityMatters.Plane`; the *realisation* functions below say which. -/

/-- The **body** axis: fat robots -- closed unit discs that may not overlap --
or point robots [Suzuki1999Formation]; [Czyzowicz2009Fat]. -/
inductive PlaneBody where
  /-- fat robots: unit discs -/
  | fat : PlaneBody
  /-- point robots -/
  | point : PlaneBody
  deriving DecidableEq, Repr

/-- The **body** axis in the order of the atlas: fat robots assume nothing, and
point robots -- which may share a point -- are the stronger assumption. -/
instance : AtlasAxis PlaneBody where
  level := fun b => match b with
    | .fat => 0
    | .point => 1
  none := .fat
  level_eq_zero_iff := by intro b; cases b <;> decide

/-- The **scheduler** axis: when the robots act [Suzuki1999Formation], §2;
[Flocchini1999Hard]. -/
inductive PlaneScheduler where
  /-- asynchronous -/
  | async : PlaneScheduler
  /-- semi-synchronous -/
  | ssync : PlaneScheduler
  /-- sequential: one robot per round -/
  | sequential : PlaneScheduler
  /-- fully synchronous -/
  | fsync : PlaneScheduler
  /-- **k-bounded asynchrony** (hub task 368, [Katreniak2011Convergence] p. 128,
  [Kirkpatrick2024Separating] Sect. 2.3.1 p. 10): the event runs of `async`, in which between a
  robot's *Look* and the end of its *Move* every other robot looks at most `k` times
  (`Assumptions/Model/Scheduler/KAsync.lean`, the constraint `PlaneEventRun.KBoundedOn k`). -/
  | kAsync : ℕ → PlaneScheduler
  deriving DecidableEq, Repr

/-- The **scheduler** axis in the order of the atlas: the asynchronous scheduler
assumes nothing, the semi-synchronous one assumes that the cycles of a round are
atomic, and the sequential and the fully synchronous ones are the two strongest
values (they are at the same level, and they are not comparable with each other:
[Flocchini2026Universal]).  The k-bounded asynchronous scheduler (hub task 368) assumes more than
the asynchronous one and less than the semi-synchronous one (every round run is 1-bounded,
`PlaneEvents.roundRun_kBounded_one`); the integer levels leave no step between the two, so it shares
level 1 with the semi-synchronous one. -/
instance : AtlasAxis PlaneScheduler where
  level := fun s => match s with
    | .async => 0
    | .ssync => 1
    | .sequential => 2
    | .fsync => 2
    | .kAsync _ => 1
  none := .async
  level_eq_zero_iff := by intro s; cases s <;> first | decide | simp

/-- The **k-bounded** scheduler values (hub task 368): the only ones whose event runs carry a
constraint of the scheduler (`Scheduler.Meaning.eventRun`). -/
def PlaneScheduler.boundedAsync : PlaneScheduler → Bool
  | .kAsync _ => true
  | _ => false

/-- The **memory** axis: the light the robots carry [Das2016Lights], §1;
[Flocchini2016Constant], §2. -/
inductive PlaneMemory where
  /-- oblivious: no light at all -/
  | oblivious : PlaneMemory
  /-- internal light only (FSTA) -/
  | fsta : PlaneMemory
  /-- external light only (FCOM) -/
  | fcom : PlaneMemory
  /-- full light (LUMI) -/
  | lights : PlaneMemory
  deriving DecidableEq, Repr

/-- The **memory** axis in the order of the atlas: the oblivious robots assume
nothing, the internal and the external light are the two values of level 1 -- they
are alternatives, and they do not imply each other ([Flocchini2016Constant], §2) --
and the full light is the strongest one ([Das2016Lights], §1). -/
instance : AtlasAxis PlaneMemory where
  level := fun m => match m with
    | .oblivious => 0
    | .fsta => 1
    | .fcom => 1
    | .lights => 2
  none := .oblivious
  level_eq_zero_iff := by intro m; cases m <;> decide

/-- The **frames** axis: how much the robots agree about their local coordinate
systems [Flocchini1999Hard]; [Suzuki1999Formation]. -/
inductive PlaneFrames where
  /-- no agreement -/
  | none : PlaneFrames
  /-- common chirality -/
  | chirality : PlaneFrames
  /-- agreement on one axis -/
  | oneAxis : PlaneFrames
  /-- common compass -/
  | compass : PlaneFrames
  deriving DecidableEq, Repr

/-- The **frames** axis in the order of the atlas: no agreement assumes nothing,
the common chirality and the one-axis agreement are the two values of level 1 --
they are alternatives, and they do not imply each other -- and the common compass
is the strongest one ([Flocchini2008Arbitrary]; [Suzuki1999Formation]). -/
instance : AtlasAxis PlaneFrames where
  level := fun f => match f with
    | .none => 0
    | .chirality => 1
    | .oneAxis => 1
    | .compass => 2
  none := .none
  level_eq_zero_iff := by intro f; cases f <;> decide

/-- The **unit of distance** of the robots' local frames (11 Nov 2026): how the *scale* of a
robot's frame may change from one *Look* to the next.  The survey's `frames` axis speaks of the
directions only, so this is not an axis of the survey and it does not enter the assumptions of a
variant; the generator routes it per variant from the sources (`PLANE_UNIT_ROUTING` in
`scripts/generate_models.py`, `proof/plane-unit-distance-fix.md`).

* `variable` (the default, and the reading of every variant the table does not route): the
  adversary may rescale a robot's frame at every *Look* -- Variable Disorientation,
  [Masuzawa2026Disorientation] §2: "at every Look phase the adversary may independently apply an
  arbitrary rotation, reflection, and scaling to each robot's local coordinate system";
* `fixed`: every robot keeps **its own** unit of distance throughout the run, while its
  rotation and reflection may still change at every *Look* -- VD + Fixed Unit Distance,
  [Masuzawa2026Disorientation] §2: "the scaling factor of each robot's local coordinate system
  remains fixed throughout the execution"; [Flocchini2016Constant] §2: "each robot has its own
  coordinate system and its own unit distance, which may differ from each other";
* `known`: every robot measures in the global unit, the one in which the minimum move `δ` of
  the movement axis is stated (`.nonRigid 1`: `δ = 1`), so the program **knows `δ`** in its own
  coordinates -- [Flocchini2016Constant] §5: "knowing δ implies also that the robots can agree on
  a unit distance".  Rotations and reflections may still change at every *Look*. -/
inductive PlaneUnit where
  /-- the scale may change at every *Look* (variable disorientation) -/
  | variable : PlaneUnit
  /-- every robot keeps its own scale (fixed unit distance) -/
  | fixed : PlaneUnit
  /-- every robot's unit is the global one, in which `δ` is stated: `δ` is known -/
  | known : PlaneUnit
  deriving DecidableEq, Repr

/-- The constraint of a unit value on the scales `sc t i` of the frames of a run (`t` a round
or an event time, `i` a robot). -/
def PlaneUnit.Holds {k : ℕ} : PlaneUnit → (ℕ → Fin k → ℝ) → Prop
  | .variable, _ => True
  | .fixed, sc => ∃ s : Fin k → ℝ, ∀ t i, sc t i = s i
  | .known, sc => ∀ t i, sc t i = 1

/-- A frames constraint `P` strengthened by the unit constraint on the scales `sc`.  For the
default `variable` it is `P` itself, **definitionally**, so the variants that route no unit keep
their models unchanged. -/
def PlaneUnit.withUnit {k : ℕ} (u : PlaneUnit) (P : Prop) (sc : ℕ → Fin k → ℝ) : Prop :=
  match u with
  | .variable => P
  | .fixed => P ∧ PlaneUnit.Holds .fixed sc
  | .known => P ∧ PlaneUnit.Holds .known sc

/-- **Forget the unit constraint**: a frames constraint `P` strengthened by the unit constraint
still gives `P` (by cases on the unit; for `variable` it is `P` itself).  Used to recover the
plain frames condition from a hypothesis `axes.unit.withUnit …`, for instance in
`Assemble/Plane/FramePersistenceTransfer.lean`, `ComposeAdmissible.lean` and
`OpaqueEventAbs.lean`. -/
theorem PlaneUnit.withUnit.left {k : ℕ} {u : PlaneUnit} {P : Prop} {sc : ℕ → Fin k → ℝ}
    (h : u.withUnit P sc) : P := by
  cases u
  · exact h
  · exact h.1
  · exact h.1

/-- **The unit constraint half**: a frames constraint strengthened by the unit constraint on the
scales `sc` gives the unit constraint `u.Holds sc` itself (trivial for `variable`).  It is the
second projection of `PlaneUnit.withUnit`, and `PlaneUnit.withUnit.map` uses it. -/
theorem PlaneUnit.withUnit.holds {k : ℕ} {u : PlaneUnit} {P : Prop} {sc : ℕ → Fin k → ℝ}
    (h : u.withUnit P sc) : u.Holds sc := by
  cases u
  · trivial
  · exact h.2
  · exact h.2

/-- **Introduce the unit-strengthened constraint**: a frames constraint `P` together with the unit
constraint `u.Holds sc` gives `u.withUnit P sc`.  It is the converse of `withUnit.left` and
`withUnit.holds`, and the way the proofs build the frames hypothesis of a run, for instance in
`Assemble/Plane/SeparationAsync.lean`, `ComposeAdmissible.lean` and
`Assemble/Plane/EventRunExists.lean`. -/
theorem PlaneUnit.withUnit_intro {k : ℕ} {u : PlaneUnit} {P : Prop} {sc : ℕ → Fin k → ℝ}
    (hP : P) (hu : u.Holds sc) : u.withUnit P sc := by
  cases u
  · exact hP
  · exact ⟨hP, hu⟩
  · exact ⟨hP, hu⟩

/-- **Frames of the global unit meet every unit constraint.** -/
theorem PlaneUnit.holds_of_one {k : ℕ} (u : PlaneUnit) {sc : ℕ → Fin k → ℝ}
    (h : ∀ t i, sc t i = 1) : u.Holds sc := by
  cases u
  · trivial
  · exact ⟨fun _ => 1, h⟩
  · exact h

/-- The unit constraints are closed under re-indexing the times. -/
theorem PlaneUnit.Holds.comp {k : ℕ} {u : PlaneUnit} {sc : ℕ → Fin k → ℝ}
    (h : u.Holds sc) (f : ℕ → ℕ) : u.Holds (fun t => sc (f t)) := by
  cases u
  · trivial
  · obtain ⟨s, hs⟩ := h
    exact ⟨s, fun t i => hs (f t) i⟩
  · exact fun t i => h (f t) i

/-- **Weaken the frames constraint and re-index the times**: from `u.withUnit P sc`, an implication
`P → Q` and a map `f` of times, get `u.withUnit Q (fun t => sc (f t))`.  The proof combines
`withUnit.left`, `withUnit.holds`, `PlaneUnit.Holds.comp` and `withUnit_intro`.  Used in
`Assemble/Plane/FramePersistenceTransfer.lean`, `FramePersistenceFacts.lean` and
`ComposeFacts.lean`. -/
theorem PlaneUnit.withUnit.map {k : ℕ} {u : PlaneUnit} {P Q : Prop} {sc : ℕ → Fin k → ℝ}
    (h : u.withUnit P sc) (hPQ : P → Q) (f : ℕ → ℕ) : u.withUnit Q (fun t => sc (f t)) :=
  PlaneUnit.withUnit_intro (hPQ h.left) (h.holds.comp f)

/-- The **movement** axis: whether a move reaches the destination
[Prencipe2007Impossibility], §2. -/
inductive PlaneMovement where
  /-- non-rigid moves, with a minimum distance `δ` -/
  | nonRigid : ℝ → PlaneMovement
  /-- rigid moves -/
  | rigid : PlaneMovement
  deriving DecidableEq

/-- The **level** of a movement on the atlas: the non-rigid moves assume nothing,
and the rigid ones -- every move reaches its destination -- are the stronger
assumption ([Prencipe2007Impossibility], §2).

The value of the axis carries a *parameter* -- the minimum distance `δ` a
non-rigid move travels -- so the axis has no level-0 value in the atlas's sense:
several values of the axis share a level.  The id of the value does not depend on
the parameter (`PlaneMovement.id`), and the parameter is a constant of the model,
unknown to the robots. -/
def PlaneMovement.level : PlaneMovement → ℕ
  | .nonRigid _ => 0
  | .rigid => 1

/-- **Rigid moves are the stronger assumption**: they are at a higher level than
the non-rigid ones. -/
theorem PlaneMovement.rigid_level (δ : ℝ) : PlaneMovement.level (.nonRigid δ) < PlaneMovement.level .rigid :=
  Nat.zero_lt_one

/-- The **multiplicity** axis: what the snapshot says about the number of
robots at an occupied point [Prencipe2007Impossibility].

The three values of the axis are the three of the common axis,
`MobilityMatters.Common.Multiplicity`, and the realisation below says which one
each of them stands for: the plane defines no value of the multiplicity axis of
its own, and the three snapshots of `Plane/Robots.lean` are the three common
views of the same configuration
(`MobilityMatters.Plane.plainSnapshot_eq_observe_none` and its two siblings). -/
inductive PlaneMultiplicity where
  /-- no multiplicity detection -/
  | none : PlaneMultiplicity
  /-- weak multiplicity detection -/
  | weak : PlaneMultiplicity
  /-- strong multiplicity detection -/
  | strong : PlaneMultiplicity
  deriving DecidableEq, Repr

/-- The **multiplicity** axis in the order of the atlas: no detection assumes
nothing, weak detection assumes that a robot sees whether a point holds more than
one robot, and strong detection -- the exact number of robots at every point -- is
the strongest one ([Bouzid2013Crash]; [Pattanayak2019Crash]). -/
instance : AtlasAxis PlaneMultiplicity where
  level := fun m => match m with
    | .none => 0
    | .weak => 1
    | .strong => 2
  none := .none
  level_eq_zero_iff := by intro m; cases m <;> decide

/-- **Strong multiplicity detection determines weak detection**, in the order of
the atlas: it is at a higher level than the weak one. -/
theorem strong_assumesLess_weak : AssumesLess (α := PlaneMultiplicity) .weak .strong :=
  Or.inr (by decide)

/-- **Weak multiplicity detection determines no detection**: it is at a higher
level than the level of no detection. -/
theorem weak_assumesLess_none : AssumesLess (α := PlaneMultiplicity) .none .weak :=
  Or.inr (by decide)

/-- The **visibility** axis: how far a robot sees [Ando1999Convergence]. -/
inductive PlaneVisibility where
  /-- limited visibility, with a radius `V` -/
  | limited : ℝ → PlaneVisibility
  /-- unlimited visibility -/
  | unlimited : PlaneVisibility
  deriving DecidableEq

/-- The **level** of a visibility on the atlas: limited visibility assumes
nothing, and unlimited visibility -- every robot sees every robot -- is the
stronger assumption ([Ando1999Convergence]; [Flocchini2005Limited]).

The value of the axis carries a *parameter* -- the radius `V` -- so the axis has
no level-0 value in the atlas's sense: several values of the axis share a level.
The id of the value does not depend on the parameter (`PlaneVisibility.id`), and
the radius is a constant of the model. -/
def PlaneVisibility.level : PlaneVisibility → ℕ
  | .limited _ => 0
  | .unlimited => 1

/-- **Unlimited visibility is the stronger assumption**: it is at a higher level
than limited visibility. -/
theorem PlaneVisibility.unlimited_level (V : ℝ) :
    PlaneVisibility.level (.limited V) < PlaneVisibility.level .unlimited :=
  Nat.zero_lt_one

/-- The **opacity** axis: whether the robots hide each other
[DiLuna2014Robots]; [DiLuna2017Mutual].

The axis is **assembled** (5 Nov 2026): the *Look* of an opaque variant keeps only the
robots in sight (`PlaneAlgo.system`, `sightLook`). -/
inductive PlaneOpacity where
  /-- opaque robots: collinear robots hide each other -/
  | opaque : PlaneOpacity
  /-- transparent robots -/
  | transparent : PlaneOpacity
  deriving DecidableEq, Repr

/-- The **opacity** axis in the order of the atlas: opaque robots assume nothing,
and transparent robots -- which do not hide each other -- are the stronger
assumption ([DiLuna2014Robots]; [DiLuna2017Mutual]). -/
instance : AtlasAxis PlaneOpacity where
  level := fun o => match o with
    | .opaque => 0
    | .transparent => 1
  none := .opaque
  level_eq_zero_iff := by intro o; cases o <;> decide

/-- The **faults** axis: how much the team of robots may misbehave
[Agmon2006Fault].

The value of the axis says **how** the robots misbehave; the **budget** -- the
number of robots that may misbehave -- is a parameter of the *variant*, and it
is a field of the axes (`PlaneAxes.faultBudget`), next to this one.  The
adversary chooses which robots misbehave and when, up to the budget of the
variant; a fault-free variant has budget `0`. -/
inductive PlaneFaults where
  /-- Byzantine robots: they behave arbitrarily -/
  | byzantine : PlaneFaults
  /-- robots that may crash: they stop forever at an adversarial time -/
  | crash : PlaneFaults
  /-- no faults -/
  | none : PlaneFaults
  /-- **mobility faults** (hub task 350, [Pramanick2025Mobility] §2): a faulty robot loses the
  ability to move at an adversarial time (a move in progress ends where the robot is) but keeps
  looking, computing and setting its light; it is not told that it is faulty
  (`Assemble/Plane/MobilityFault.lean`, `Assumptions/Model/Faults/Mobility.lean`). -/
  | mobility : PlaneFaults
  deriving DecidableEq, Repr

/-- The **level** of a fault model on the atlas: the Byzantine robots assume
nothing, the crash faults are the stronger assumption ([Agmon2006Fault]), and the
absence of faults is the strongest one.

The value of the axis carries no *parameter*: the number of faulty robots is a
parameter of the variant, and not of the axis, so the axis has a level-0 value
in the atlas's sense. -/
def PlaneFaults.level : PlaneFaults → ℕ
  | .byzantine => 0
  | .crash => 1
  | .none => 2
  | .mobility => 1

/-- **No faults is the strongest assumption**: it is at a higher level than the
crash faults and than the Byzantine ones. -/
theorem PlaneFaults.none_level :
    PlaneFaults.level .crash < PlaneFaults.level PlaneFaults.none ∧
      PlaneFaults.level .byzantine < PlaneFaults.level PlaneFaults.none :=
  ⟨by simp [PlaneFaults.level], by simp [PlaneFaults.level]⟩

/-- The **algorithm** axis: the randomness of the program
[Prencipe2007Impossibility]; [Dieudonne2009Scatter]. -/
inductive PlaneRandomness where
  /-- deterministic -/
  | deterministic : PlaneRandomness
  /-- randomized -/
  | randomized : PlaneRandomness
  deriving DecidableEq, Repr

/-- The **algorithm** axis in the order of the atlas: a deterministic program
assumes nothing, and a randomised one may read random bits
([Dieudonne2009Scatter]; [Bramas2017RandomBit]). -/
instance : AtlasAxis PlaneRandomness where
  level := fun r => match r with
    | .deterministic => 0
    | .randomized => 1
  none := .deterministic
  level_eq_zero_iff := by intro r; cases r <;> decide

/-- The **identifiers** axis: how the robots are told apart
[Das2015Sequences]; [Asahiro2025MAS].

The axis is **not assembled** in the model of this file, for the reason given in
the section on the axes that are not assembled yet. -/
inductive PlaneIds where
  /-- anonymous robots: they all run the same algorithm -/
  | anonymous : PlaneIds
  /-- homonymous robots: they carry `ℓ` labels -/
  | homonymous : ℕ → PlaneIds
  /-- distinct identifiers (eponymous) -/
  | unique : PlaneIds
  deriving DecidableEq, Repr

/-- The **level** of the identifiers on the atlas: the anonymous robots assume
nothing, the homonymous ones -- `ℓ` labels that may repeat -- are the stronger
assumption, and the distinct identifiers are the strongest one
([Das2015Sequences]; [Asahiro2025MAS]).

The value of the axis carries a *parameter* -- the number `ℓ` of labels -- so the
axis has no level-0 value in the atlas's sense: several values of the axis share
a level.  The id of the value does not depend on the parameter
(`PlaneIds.id`). -/
def PlaneIds.level : PlaneIds → ℕ
  | .anonymous => 0
  | .homonymous _ => 1
  | .unique => 2

/-- **Distinct identifiers are the strongest assumption**: they are at a higher
level than the homonymous ones and than the anonymous ones. -/
theorem PlaneIds.unique_level (ℓ : ℕ) :
    PlaneIds.level (.homonymous ℓ) < PlaneIds.level PlaneIds.unique ∧
      PlaneIds.level PlaneIds.anonymous < PlaneIds.level PlaneIds.unique :=
  ⟨by simp [PlaneIds.level], by simp [PlaneIds.level]⟩

/-! ### The ids the survey records -/

/-- The id the survey records for a body. -/
def PlaneBody.id : PlaneBody → String
  | .fat => "fat"
  | .point => "point"

/-- The id the survey records for a scheduler. -/
def PlaneScheduler.id : PlaneScheduler → String
  | .async => "async"
  | .ssync => "ssync"
  | .sequential => "sequential"
  | .fsync => "fsync"
  | .kAsync _ => "k-async"

/-- The id the survey records for a memory model. -/
def PlaneMemory.id : PlaneMemory → String
  | .oblivious => "oblivious"
  | .fsta => "fsta"
  | .fcom => "fcom"
  | .lights => "lights"

/-- The id the survey records for a value of the `frames` axis. -/
def PlaneFrames.id : PlaneFrames → String
  | .none => "none"
  | .chirality => "chirality"
  | .oneAxis => "one-axis"
  | .compass => "compass"

/-- The id the survey records for a movement. -/
def PlaneMovement.id : PlaneMovement → String
  | .nonRigid _ => "non-rigid"
  | .rigid => "rigid"

/-- The id the survey records for a level of multiplicity detection. -/
def PlaneMultiplicity.id : PlaneMultiplicity → String
  | .none => "none"
  | .weak => "weak"
  | .strong => "strong"

/-- The id the survey records for a visibility. -/
def PlaneVisibility.id : PlaneVisibility → String
  | .limited _ => "limited"
  | .unlimited => "unlimited"

/-- The id the survey records for an opacity. -/
def PlaneOpacity.id : PlaneOpacity → String
  | .opaque => "opaque"
  | .transparent => "transparent"

/-- The id the survey records for a fault model. -/
def PlaneFaults.id : PlaneFaults → String
  | .byzantine => "byzantine"
  | .crash => "crash"
  | .none => "none"
  | .mobility => "mobility"

/-- The id the survey records for the randomness of the algorithm. -/
def PlaneRandomness.id : PlaneRandomness → String
  | .deterministic => "deterministic"
  | .randomized => "randomized"

/-- The id the survey records for the identifiers of the robots. -/
def PlaneIds.id : PlaneIds → String
  | .anonymous => "anonymous"
  | .homonymous _ => "homonymous"
  | .unique => "unique"

/-- The **memory**: the light access of the value, that is, which colours the
robots read in their *Look*. -/
def PlaneMemory.access : PlaneMemory → LightAccess
  | .oblivious => .none
  | .fsta => .own
  | .fcom => .others
  | .lights => .both

/-- The **movement**: the movement of the plane's system. -/
def PlaneMovement.movement : PlaneMovement → Plane.Movement
  | .rigid => .rigid
  | .nonRigid δ => .nonRigid δ

/-- The **multiplicity**: the level of multiplicity detection the snapshot of
the robots carries.  The level is the one of the common axis,
`MobilityMatters.Common.Multiplicity`: the plane defines no value of its own,
and the three snapshots of `Plane/Robots.lean` are the three common views of the
same configuration. -/
def PlaneMultiplicity.level : PlaneMultiplicity → Common.Multiplicity
  | .none => .none
  | .weak => .weak
  | .strong => .strong

/-- The **visibility**: the visibility of the plane's system. -/
def PlaneVisibility.visibility : PlaneVisibility → Plane.Visibility
  | .unlimited => .unlimited
  | .limited V => .limited V

/-! ## The axes that are not assembled yet

One axis of the atlas has no component in the model of this file, and the reason
is recorded here.  (The **opacity** axis was the other one until 5 Nov 2026; it is now
assembled in the *Look* of `PlaneAlgo.system`, without touching `Plane/LCM.lean`: the
system of a transparent variant is `planeLightSystem` itself, and the system of an opaque
variant replaces its *Look* by `sightLook`.)

* The **identifiers** axis ([Das2015Sequences], [Asahiro2025MAS]): the engine of
  `Common/Round.lean` runs *one* program for all the robots, so the assembled
  model is the anonymous one.  The homonymous and the eponymous models need a
  program per label, which the engine does not have.

The **algorithm** axis is assembled, but with a caveat: the engine draws no
random bits in a cycle.  The random bits of the randomized models of the survey
([Dieudonne2009Scatter], [Bramas2017RandomBit]) are modelled here as the
*state* the robots carry -- a tape of random bits, `planeState` -- which the
adversary may choose when the execution starts.  The model is therefore a
weakening of the survey's randomized models, and no conclusion about them follows
from it.  The *deterministic* value is assembled faithfully: the program of a
deterministic algorithm does not read the state the robots carry
(`Common.StateBlind`), so that the destination is a function of the snapshot
alone, as [Prencipe2007Impossibility] requires.
-/

/-! ## The axes of a variant -/

/-- The **axes** of a variant of the model "robots in the plane": one field per
axis of the atlas. -/
structure PlaneAxes where
  /-- the body of the robots -/
  body : PlaneBody
  /-- the scheduler -/
  scheduler : PlaneScheduler
  /-- the memory of the robots: their light -/
  memory : PlaneMemory
  /-- the agreement on the coordinates -/
  frames : PlaneFrames
  /-- the movement -/
  movement : PlaneMovement
  /-- the multiplicity detection -/
  multiplicity : PlaneMultiplicity
  /-- the visibility -/
  visibility : PlaneVisibility
  /-- the opacity -/
  opacity : PlaneOpacity
  /-- the faults -/
  faults : PlaneFaults
  /-- the **fault budget** of the variant: the number of robots that may misbehave.
      The budget is a parameter of the *variant*, and it is fixed in the model:
      the adversary chooses which robots misbehave and when, up to the budget.
      A fault-free variant has budget `0`. -/
  faultBudget : ℕ
  /-- the randomness of the algorithm -/
  algorithm : PlaneRandomness
  /-- the identifiers of the robots -/
  ids : PlaneIds
  /-- The crash variant tolerates every budget below the team size. -/
  crashAllButOne : Bool := false
  /-- The axes the survey **records** for the variant even at their level-0 value (5 Nov
  2026): the assumptions write them down whatever their value, as the survey does
  ("`body = fat`" in the fat variants of `mutual-visibility`, "`opacity = opaque`" in
  `gathering/crash-one-axis-opaque`).  It changes the assumptions only, not the model. -/
  recorded : List String := []
  /-- Require a connected initial visibility graph for point-robot gathering. -/
  connectedGatheringStart : Bool := false
  /-- A connected-start variant has point robots and a nonnegative limited radius. -/
  connectedGatheringStart_valid : connectedGatheringStart = true →
      body = .point ∧ ∃ V, visibility = .limited V ∧ 0 ≤ V := by
    simp_all
  /-- **The atomic-round reading of ASYNC** (11 Nov 2026).  `false` (the default, and the value
  of every generated variant): the runs of the `async` scheduler are the **event runs** of
  `Assemble/PlaneEventModel.lean` -- separate *Look*, *Compute*, *Move* events, stale snapshots,
  robots seen while moving.  `true`: the runs of the `async` value are the old fair round runs
  (atomic Look–Compute–Move cycles, the "SSYNC SEMANTICS" of the trackers before 11 Nov 2026);
  it is kept only to state the superseded round proofs (`…_ssync`).  The value is read only
  when the scheduler is `async`. -/
  atomicAsync : Bool := false
  /-- **The unit of distance** of the frames (11 Nov 2026, `PlaneUnit`): `variable` (the
  default: the scale may change at every *Look*), `fixed` (each robot keeps its own unit) or
  `known` (the global unit, in which `δ` is stated: the program knows `δ`).  Routed per variant
  by the generator from the sources; not an assumption the survey records. -/
  unit : PlaneUnit := .variable
  /-- **FCOM `Keep`** (11 Nov 2026, `proof/plane-fcom-keep-terminate.md`): `true` lets a
  program leave its light unchanged at a *Compute* (`PlaneAlgo.keep`), the empty light update of
  [Masuzawa2026Disorientation] §2.1 ("In both FSTA and FCOM, Keep denotes the empty update and
  leaves the entire light unchanged").  `false` (the default): every *Compute* writes the
  colour the program computes, as in [Flocchini2016Constant] §2 (the light "is set by the robot
  during each Compute phase").  Read only in the **event runs** (`EventAsync`); routed per
  variant by the generator (`PLANE_PROGRAM_ROUTING`); not an assumption the survey records. -/
  keepLight : Bool := false
  /-- **Termination** (11 Nov 2026, `proof/plane-fcom-keep-terminate.md`): `true` lets a
  program terminate at a *Compute* (`PlaneAlgo.halt`): the robot writes its light and stops for
  ever, visible with that light (the `terminate` of [Flocchini2016Constant], Algorithms 1, 2, 4
  and 5).  Fairness then concerns the robots that never terminate (`PlaneEventAdmitted`).
  `false` (the default): no robot terminates.  Read by the **event runs** and, in a variant built
  with the halt-aware builder `Compose.composeHaltT` (`Assemble/Plane/Halt.lean`, hub task 1405),
  by the **round runs** (`PlaneRun.HaltsAtRound`); routed per variant by the generator; not an
  assumption the survey records. -/
  terminate : Bool := false
  /-- The axes whose value the **source fixes and the survey does not record** (17 Nov 2026, hub
  task 122): the model has the value, and the assumptions do not write the axis down, whatever
  its value.  `k-grouping/no-compass` fixes `multiplicity = strong` ([Efrima2009Partition]
  p. 1356: "it is assumed that a robot can tell the number of robots residing in the same
  point"), which the survey's record of the variant leaves out.  The generator routes it per
  variant (`PLANE_UNRECORDED_FIXED`); the default `[]` changes nothing.  It changes the
  assumptions only, not the model. -/
  unrecorded : List String := []
  /-- Use boundary-point sight for an opaque fat body (hub #718). -/
  fatBoundarySight : Bool := false

/-- Fix an instance's range in every Look of its run. This route uses an arbitrary
fat start, independent of the connected-start condition for point robots. -/
def PlaneAxes.withVisibilityRange (axes : PlaneAxes) (V : ℝ) : PlaneAxes :=
  { axes with
    visibility := .limited V
    connectedGatheringStart := false
    connectedGatheringStart_valid := by simp }

/-! ## The goal of a family, and its measures -/

/-- The **families** of the model "robots in the plane" whose goal the assembler
packages: the gathering family, the pattern-formation family and the mutual-visibility
family. -/
inductive PlaneFamily where
  /-- gathering: all the robots meet at one point and stay there -/
  | gathering : PlaneFamily
  /-- pattern formation: the robots form a pattern and stay there -/
  | patternFormation : PlaneFamily
  /-- mutual visibility: the robots reach, without colliding, a configuration in which every
  robot sees every other one (5 Nov 2026) -/
  | mutualVisibility : PlaneFamily
  /-- uniform circle formation: the robots reach the vertices of a regular `n`-gon, one
  robot on each vertex, and stay there (5 Nov 2026) -/
  | uniformCircle : PlaneFamily
  /-- scattering: the robots, possibly starting on common points, reach pairwise distinct
  points and stay there (5 Nov 2026) -/
  | scattering : PlaneFamily
  /-- k-grouping: the robots, starting on distinct points, split into `k` groups of `n / k`
  robots that converge, the groups staying apart ([Efrima2009Partition] §1, `Partition(n, k)`;
  17 Nov 2026, hub task 122).  The number `k` of groups is the number of points of the
  instance's pattern -/
  | kGrouping : PlaneFamily
  /-- convergence: the robots get arbitrarily close to one common limit point
  ([Cohen2005Gravitational] §1.1, `Specs.Converges`; 17 Nov 2026, hub task 123) -/
  | convergence : PlaneFamily
  /-- universal pattern formation: from any start, the robots form the set pattern of the instance,
  of 2 to n points, and stop ([Flocchini2026Universal] §2.3, UPF*; 25 Nov 2026, hub task 716) -/
  | universalPatternFormation : PlaneFamily
  /-- circle formation: the robots, starting on distinct points, reach distinct points of one
  circle (frozen there, or on one fixed circle while moving: `PlaneGoal.circleOnCircle`) (hub
  task 352) -/
  | circleFormation : PlaneFamily
  deriving DecidableEq, Repr

/-- The **readings** of the goal of the pattern-formation family: the family has
no perpetual goal, and the four readings differ in the similarity the pattern
is formed by and in whether the robots stop at it ([Suzuki1999Formation], §2;
[Bramas2016Probabilistic]). -/
inductive PatternReading where
  /-- the pattern is formed and kept -/
  | goal : PatternReading
  /-- the pattern is formed up to a direct similarity and kept -/
  | direct : PatternReading
  /-- the robots stop at the pattern -/
  | terminating : PatternReading
  /-- a pattern with a point of multiplicity is formed and kept -/
  | multiplicity : PatternReading
  /-- fat robots: the discs never overlap, and the robots stop at the pattern
      (`Survey.PatternFormation.GoalFat`, 5 Nov 2026) -/
  | fat : PatternReading
  deriving DecidableEq, Repr

/-- The **readings** of the goal of the family `mutual-visibility`
(`Survey/MutualVisibility/Goal.lean`): the robots reach a configuration in which every robot
sees every other one, without collisions (`Goal`); the same, and they stop there for good
(`GoalTerminating`, the reading of [DiLuna2017Mutual] §7); from some round on they see each
other for good (`GoalPermanent`, §1.2); the fat reading, with unit discs that never overlap
and the sight `SeesFat` (`GoalFat`). -/
inductive VisibilityReading where
  /-- reach mutual visibility, never collide -/
  | goal : VisibilityReading
  /-- reach mutual visibility and stop there for good -/
  | terminating : VisibilityReading
  /-- see each other for good from some round on -/
  | permanent : VisibilityReading
  /-- fat robots: the discs never overlap, and every robot sees every other one -/
  | fat : VisibilityReading
  deriving DecidableEq, Repr

/-- The **measure** a family of the model is scored by. -/
inductive PlaneMeasure where
  /-- the number of rounds the algorithm needs -/
  | rounds : PlaneMeasure
  /-- the number of colours of the light of each robot -/
  | colours : PlaneMeasure
  deriving DecidableEq, Repr

/-- The **team** of the family `gathering`: any number of robots, two robots
(the rendezvous), or at least three robots.  It is the one axis the family adds
to the axes of the model, and its three values are the three the survey records
for the `team` axis of the family (`data/problems/gathering.json`); the
conditions they stand for are the ones of `MobilityMatters.Problems`
(`GatherAny`, `GatherTwo` and `GatherThreePlus`). -/
inductive Team where
  /-- any number of robots -/
  | any : Team
  /-- exactly two robots -/
  | two : Team
  /-- at least three robots -/
  | threePlus : Team
  deriving DecidableEq, Repr

/-- The **team** axis in the order of the atlas: "any `n`" assumes nothing, and
the two values of level 1 -- the rendezvous and the `n ≥ 3` teams -- are
alternatives that do not imply each other. -/
instance : AtlasAxis Team where
  level := fun t => match t with
    | .any => 0
    | .two => 1
    | .threePlus => 1
  none := .any
  level_eq_zero_iff := by intro t; cases t <;> decide

/-- The id the survey records for a team. -/
def Team.id : Team → String
  | .any => "any"
  | .two => "two"
  | .threePlus => "three-plus"

/-- **Which robots the goal reads**, in a faulty variant: all of them (`all`), the correct
ones -- read from the fault witness of the run -- (`correct`), or, for the rendezvous with a
crash, the correct robot reaching the crashed one (`reachesCrashed`, gathering only).  The
family `mutual-visibility` reads `all` and `correct` (5 Nov 2026); for it `reachesCrashed`
reads as `all`. -/
inductive GatheringKind where
  | all
  | correct
  | reachesCrashed
  deriving DecidableEq, Repr

/-- The **goal** of a family of the model, with the measure it is scored by: the
family, the reading of its goal, the measure, and the team the family asks for
-- the one axis the family `gathering` adds to the axes of the model.

The model of `MobilityMatters.Formalization.Framework` carries *both* measures
the survey records -- the number of colours of the light and the time -- so the
assembled model reports both of them, whatever the measure the family is scored
by. -/
structure PlaneGoal where
  /-- the family -/
  family : PlaneFamily
  /-- the reading of the goal of the family -/
  reading : PatternReading
  /-- the measure the family is scored by -/
  measure : PlaneMeasure
  /-- the team the family asks for -/
  team : Team
  /-- Which robots must gather, or whether rendezvous must reach a crash. -/
  gatheringKind : GatheringKind := .all
  /-- For pattern formation: the patterns of the instances are **sets** (no point of
  multiplicity), as the sources of the variant assume ([Flocchini2008Arbitrary] §2.3:
  "a pattern P is a set of points", every configuration has "no position occupied by
  more than one robot").  `false` (the default) admits patterns with multiplicities, as
  [Cicerone2019Asynchronous] and [Cicerone2021Solving] do.  The gathering family does
  not read it. -/
  patternSet : Bool := false
  /-- For mutual visibility: the reading of the goal (`VisibilityReading`); the other
  families do not read it. -/
  visibilityReading : VisibilityReading := .terminating
  /-- For scattering (5 Nov 2026): `none` reads the plain goal `Survey.Scattering.Scatters`;
  `some V` reads the connectivity-preserving goal of radius `V`
  (`Survey.Scattering.ScattersPreservingVisibility V`, [Izumi2018Connectivity]) from a start
  whose visibility graph is connected.  The other families do not read it. -/
  scatterRadius : Option ℝ := none
  /-- For circle formation (hub task 352): `false` (the default) reads the frozen goal
  (`Survey.CircleFormation.Goal`), `true` the goal on one fixed circle, the robots possibly
  moving on it (`Survey.CircleFormation.GoalOnCircle`, [Defago2008NonUniform] Problem 3.2 p. 8).
  The other families do not read it. -/
  circleOnCircle : Bool := false
  /-- For near-gathering (hub task 723): the goal radius `V` (`1` by scaling, ruling of
  6 Dec 2026: both sources take any `V > 0` and their algorithms are similarity-invariant).  Read
  by `Family.NearGathering.Goal.meaning`; the other families do not read it. -/
  nearRadius : ℝ := 1
  /-- For near-gathering (hub task 723): `some σ` reads the strong start of [Pagli2015Near]
  (visibility graph of radius `V - σ` connected), `none` the start of [Castenow2022Unifying]
  (visibility graph of radius `V` connected).  The other families do not read it. -/
  nearSigma : Option ℝ := none

/-- The **assumptions the family adds** to the axes of the model: the team of the
family `gathering`, which is the one axis the family has of its own.

The survey writes an axis down in the assumptions of a variant only when the
variant departs from the level-0 value of the axis, and the level-0 value of the
`team` axis is "any `n`": so the team is written down when the family asks for
the rendezvous or for `n ≥ 3` robots, and it is left implicit when the family
asks for any number of robots. -/
def PlaneGoal.familyAssumptions (goal : PlaneGoal) : Assumptions :=
  match goal.family with
  | .gathering => if goal.team = .any then [] else [("team", goal.team.id)]
  | .patternFormation => []
  | .mutualVisibility => []
  | .uniformCircle => []
  | .scattering => []
  | .kGrouping => []
  | .convergence => []
  | .universalPatternFormation => []
  | .circleFormation => []

/-- The **team** the family asks for: any number of robots, exactly two robots
(the rendezvous), or at least three robots.  The three conditions are the ones of
`MobilityMatters.Problems`: `GatherAny`, `GatherTwo` and `GatherThreePlus`. -/
def TeamOk (t : Team) (k : ℕ) : Prop :=
  match t with
  | .any => MobilityMatters.Problems.GatherAny k
  | .two => MobilityMatters.Problems.GatherTwo k
  | .threePlus => MobilityMatters.Problems.GatherThreePlus k

/-- The **goal of the family `gathering`**: all the robots meet at one point and
stay there, scored by the number of rounds it takes. -/
def gatheringGoal (team : Team) : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := team

/-- The **goal of the family `pattern-formation`**: the robots form the pattern
of the instance and keep it, scored by the number of rounds it takes. -/
def patternFormationGoal (reading : PatternReading) : PlaneGoal where
  family := .patternFormation
  reading := reading
  measure := .rounds
  team := .any

/-- The **goal of the family `mutual-visibility`** (5 Nov 2026), with the reading `r` and the
robots it reads (`kind`: all of them, or the correct ones of a faulty variant). -/
def mutualVisibilityGoal (r : VisibilityReading) (kind : GatheringKind := .all) : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  gatheringKind := kind
  visibilityReading := r

/-- The **goal of the family `uniform-circle-formation`** (5 Nov 2026): the robots reach the
vertices of a regular `n`-gon, one robot on each vertex, and stay there
(`Survey.UniformCircleFormation.Goal`, the specification `Specs.FormsRegularPolygon`),
scored by the time in epochs of the round schedule (rounds under FSYNC).  The family reads
neither the pattern of the instance nor the reading of the pattern-formation family. -/
def uniformCircleGoal : PlaneGoal where
  family := .uniformCircle
  reading := .goal
  measure := .rounds
  team := .any

/-- The **goal of the family `scattering`** (5 Nov 2026), with the radius `r` of the
connectivity-preserving reading (`none`: the plain goal). -/
def scatteringGoal (r : Option ℝ := none) : PlaneGoal where
  family := .scattering
  reading := .goal
  measure := .rounds
  team := .any
  scatterRadius := r

/-! ## The assumptions of a variant

The survey writes down an axis in the assumptions of a variant only when the
variant departs from the level-0 value of the axis, which is the value the
families leave implicit (`body = fat`, `scheduler = async`,
`memory = oblivious`, `frames = none`, `movement = non-rigid`,
`multiplicity = none`, `visibility = limited`, `opacity = opaque`,
`faults = byzantine`, `algorithm = deterministic`, `ids = anonymous`).  The
`team` of the family `gathering` is an axis of the *family*, and its level-0
value is "any `n`": it is written down when the family asks for the rendezvous
or for `n ≥ 3` robots, and it is left implicit otherwise. -/

/-- The **level-0 value** of each axis of the model: the value the families leave
implicit, that is, the value the survey does not write down in the assumptions of
a variant. -/
def axisDefault : String → String
  | "algorithm" => "deterministic"
  | "body" => "fat"
  | "faults" => "byzantine"
  | "frames" => "none"
  | "ids" => "anonymous"
  | "memory" => "oblivious"
  | "movement" => "non-rigid"
  | "multiplicity" => "none"
  | "opacity" => "opaque"
  | "scheduler" => "async"
  | "visibility" => "limited"
  | _ => ""

/-- The **value of each axis** of the model, in the alphabetical order of the axis
names. -/
def axisValues (axes : PlaneAxes) : List (String × String) :=
  [("algorithm", axes.algorithm.id), ("body", axes.body.id),
   ("faults", axes.faults.id), ("frames", axes.frames.id),
   ("ids", axes.ids.id), ("memory", axes.memory.id),
   ("movement", axes.movement.id), ("multiplicity", axes.multiplicity.id),
   ("opacity", axes.opacity.id), ("scheduler", axes.scheduler.id),
   ("visibility", axes.visibility.id)]

/-- The assumptions the **axes of the model** give for a variant: the value of
each of the eleven axes, in the alphabetical order of the axis names, minus the
axes whose value is the level-0 one (unless the variant records them, `PlaneAxes.recorded`),
and minus the axes the source fixes and the survey does not record (`PlaneAxes.unrecorded`). -/
def modelAssumptions (axes : PlaneAxes) : Assumptions :=
  (axisValues axes).filter fun p =>
    (p.2 ≠ axisDefault p.1 ∨ p.1 ∈ axes.recorded) ∧ p.1 ∉ axes.unrecorded

/-- Insert an assumption in a list of assumptions, keeping the alphabetical
order of the axis names. -/
def insertAssumption (a : String × String) (l : Assumptions) : Assumptions :=
  l.filter (fun b => b.1 < a.1) ++ [a] ++ l.filter (fun b => a.1 < b.1)

/-- The **assumptions** of a variant of the model: the value of each axis of the
atlas, in the alphabetical order of the axis names, as the survey records them.
The assumptions of the family are written down as well. -/
def axesToAssumptions (axes : PlaneAxes) (goal : PlaneGoal) : Assumptions :=
  goal.familyAssumptions.foldl (fun l a => insertAssumption a l) (modelAssumptions axes)

/-- **The axes of the model never mention the `team`**: the team is the one axis
the *family* has of its own, and the model of the axes says nothing about it. -/
theorem modelAssumptions_no_team (axes : PlaneAxes) (a : String × String)
    (ha : a ∈ modelAssumptions axes) : a.1 ≠ "team" := by
  have hmem : a ∈ axisValues axes := (List.mem_filter.mp ha).1
  simp only [axisValues, List.mem_cons] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals simp_all

/-! ## The instances and the algorithms -/

/-- An **instance** of a family of the model "robots in the plane": a configuration
of the plane with `k` robots -- where they start, and the pattern they are to
form.

The instance does **not** fix the team: the number of robots is its index, and it
is the team of the *algorithm* that the instance is for.  The team of an
algorithm is the **measure** the survey records for it -- the number of agents it
uses, `Model.agents` -- and the model matches the team of an algorithm with the
instances of that team (`PlaneConfig.WellFormed`).  An algorithm therefore does
not change its team from one instance to the next. -/
structure PlaneInstance (k : ℕ) where
  /-- the initial configuration of the `k` robots -/
  start : Config k
  /-- the pattern the robots are to form; the gathering family does not use it -/
  pattern : Multiset P

/-- The **instances of a plane family**: the configurations of the plane, each with
the number of robots it has.  This is the type of the world's instances: the
number of robots is the team of the algorithm the instance is for. -/
abbrev PlaneWorld := Σ k : ℕ, PlaneInstance k

/-- The **state** the robots of the plane carry: the trivial state for the
oblivious robots -- nothing persists from one cycle to the next -- and a tape of
random bits for the others, which is what a randomized algorithm reads
([Dieudonne2009Scatter]).  The type is fixed by the memory axis, because the
model of `Formalization/Framework.lean` quantifies the algorithms over the small
types. -/
def planeState (m : PlaneMemory) : Type :=
  match m with
  | .oblivious => Unit
  | _ => ℕ → Bool

/-- The **program of one instance**, under the axes `axes`, for a team of `k`
robots: the number of colours of the light, the state and the colour the robots
start with, and the program the robots run **with the pattern of the instance
fixed** (`PlaneProgram.at`).  This is what the engine of `Common/Round.lean` runs:
`PlaneAlgo.system`, `PlaneAlgo.algorithm` and the runs `PlaneRun` are built from it.

The algorithm of the *model* is a `PlaneProgram`, whose *Compute* also reads the
pattern; a `PlaneAlgo` is a `PlaneProgram` whose pattern input has been filled in.
A program that does not read the pattern -- every gathering program -- is a
`PlaneAlgo` lifted by `PlaneProgram.ofAlgo`, and `(PlaneProgram.ofAlgo alg).at F`
is `alg` itself, definitionally (`PlaneProgram.at_ofAlgo`).

The **team** `k` is a parameter of the algorithm: the number of robots is the
**measure** the survey records for the algorithm (`Model.agents`), and it is not
a property of an instance.  An algorithm of the team `k` runs on the instances
that have `k` robots.

There is **no declared time** (5 Nov 2026): the time of an algorithm is measured
on its runs (`PlaneTimeBound`, `assemble`), not declared by the algorithm. -/
structure PlaneAlgo (axes : PlaneAxes) (k : ℕ) where
  /-- the number of colours of the light -/
  c : ℕ
  /-- the state the robots start in -/
  init : planeState (axes.memory)
  /-- the colour the robots show at the beginning -/
  initLight : planeLight (axes.memory.access) c
  /-- the **program**: the new state, the new colour and the destination.  One
      program for all the robots, as the survey's anonymous setting requires. -/
  compute : planeView (axes.multiplicity.level) (axes.memory.access) c k →
    planeState (axes.memory) × planeLight (axes.memory.access) c × P
  /-- **keep the light** (11 Nov 2026): `true` when the *Compute* leaves the light as it is
      instead of writing the computed colour (FCOM `Keep`, [Masuzawa2026Disorientation] §2.1).
      Read only by the event runs of a variant with `keepLight`; the default never keeps. -/
  keep : planeView (axes.multiplicity.level) (axes.memory.access) c k → Bool := fun _ => false
  /-- **terminate** (11 Nov 2026): `true` when the robot stops for ever at this *Compute*,
      after writing its light, without moving ([Flocchini2016Constant], Algorithm 5 line 20).
      Read, in a variant with `terminate`, by the event runs and by the round runs of the
      halt-aware builder (`PlaneRun.HaltsAtRound`, `Assemble/Plane/Halt.lean`, hub task 1405);
      the default never terminates. -/
  halt : planeView (axes.multiplicity.level) (axes.memory.access) c k → Bool := fun _ => false

/-- An **algorithm of the model** "robots in the plane" (5 Nov 2026): a `PlaneAlgo`
whose *Compute* also reads the **pattern** the robots are to form.

**Why.**  In every source of the family `pattern-formation` the pattern is an input
of the robots: "the pattern is known initially by all robots in the system"
([Flocchini2008Arbitrary] §2.3; "the robots perform an arbitrary local computation
according to its algorithm, based only on the common knowledge of the world ... and
the observed set of points", §2.1); "the input pattern F ... perceived by a generic
robot according to its LCS" ([Cicerone2021Solving] §II, Fig. 2).  Before this change
the program read only the snapshot, so one program had to form every admitted pattern
from the same start (`Survey/PatternFormation/Scope.lean`, the old
`no_solver_multiset`).

**In which coordinates.**  The pattern is a list of coordinates that every robot
reads **in its own local coordinate system** ([Flocchini2008Arbitrary] §2.3: the
formed pattern may be "translated, rotated, scaled, and flipped ... with respect to
the input pattern P in each local coordinate system").  So the program receives the
coordinates of the instance's pattern **unchanged**: they are local coordinates
already, like the snapshot and the destination of the program, which the engine
reads in the robot's frame (`Frame.toLocal`, `Frame.toGlobal`).  The adversary's
frame is **not** applied to the pattern: the pattern of an instance is not placed in
the global plane (the goal only asks for a configuration *similar* to it), and
applying the frame to global coordinates of the pattern would hand every robot a
common landmark -- the place of the pattern in the global plane -- that the robots of
the sources do not have.

**What is fixed.**  The colours `c`, the initial state and the initial colour do not
depend on the pattern: the light is a resource of the algorithm, and its number of
colours is the measure the survey records, one number for every pattern.  The
gathering family does not read the pattern, and its programs are lifted by
`PlaneProgram.ofAlgo`. -/
structure PlaneProgram (axes : PlaneAxes) (k : ℕ) where
  /-- the number of colours of the light -/
  c : ℕ
  /-- the state the robots start in -/
  init : planeState (axes.memory)
  /-- the colour the robots show at the beginning -/
  initLight : planeLight (axes.memory.access) c
  /-- the **program**: from the pattern (in the robot's local coordinates) and the
      snapshot, the new state, the new colour and the destination. -/
  compute : Multiset P → planeView (axes.multiplicity.level) (axes.memory.access) c k →
    planeState (axes.memory) × planeLight (axes.memory.access) c × P
  /-- **keep the light** (`PlaneAlgo.keep`), from the pattern and the view -/
  keep : Multiset P → planeView (axes.multiplicity.level) (axes.memory.access) c k → Bool :=
    fun _ _ => false
  /-- **terminate** (`PlaneAlgo.halt`), from the pattern and the view -/
  halt : Multiset P → planeView (axes.multiplicity.level) (axes.memory.access) c k → Bool :=
    fun _ _ => false

/-- Run the same program with the instance's range. All program fields are copied
verbatim, so the only observable change is the set of robots in the Look. -/
def PlaneProgram.withVisibilityRange {axes : PlaneAxes} {k : ℕ}
    (prog : PlaneProgram axes k) (V : ℝ) : PlaneProgram (axes.withVisibilityRange V) k where
  c := prog.c
  init := prog.init
  initLight := prog.initLight
  compute := prog.compute
  keep := prog.keep
  halt := prog.halt

/-- The program **with the pattern `F` fixed**: the engine runs it. -/
def PlaneProgram.at {axes : PlaneAxes} (prog : PlaneProgram axes k) (F : Multiset P) :
    PlaneAlgo axes k where
  c := prog.c
  init := prog.init
  initLight := prog.initLight
  compute := prog.compute F
  keep := prog.keep F
  halt := prog.halt F

/-- A program that **does not read the pattern**: every gathering program. -/
def PlaneProgram.ofAlgo {axes : PlaneAxes} (alg : PlaneAlgo axes k) : PlaneProgram axes k where
  c := alg.c
  init := alg.init
  initLight := alg.initLight
  compute := fun _ => alg.compute
  keep := fun _ => alg.keep
  halt := fun _ => alg.halt

/-- A program that does not read the pattern runs as itself, whatever the pattern. -/
@[simp] theorem PlaneProgram.at_ofAlgo {axes : PlaneAxes} (alg : PlaneAlgo axes k)
    (F : Multiset P) : (PlaneProgram.ofAlgo alg).at F = alg := rfl

/-- The colours of a program are those of each of its instances. -/
@[simp] theorem PlaneProgram.at_c {axes : PlaneAxes} (prog : PlaneProgram axes k)
    (F : Multiset P) : (prog.at F).c = prog.c := rfl

/-! ### The opacity in the *Look* (5 Nov 2026)

The *Look* of the plane's system (`Plane/LCM.lean`) sees every robot within the radius of
the visibility.  For **opaque** robots ([DiLuna2017Mutual] §2: "a robot `r` can see a
robot `s` if and only if there is no third robot on the line segment between `r` and
`s`") the assembler cuts that view further: robot `i` sees robot `j` only when the
**sight** of the body holds -- `Plane.SeesOpaque` for point robots (no third robot on the
open segment between them), `Survey.MutualVisibility.SeesFat` for fat robots (the open
segment between the centres meets no other unit disc).  The sight is a relation on the
whole configuration; it is applied to the robots the visibility already reaches
(`sightRobots`), and the rest of the snapshot -- the frame, the robot's own position, the
multiplicity detection and the colours -- is built exactly as in `planeLightSystem`, from
the robots in sight only (`sightLook`).

The **transparent** value keeps the *Look* of `planeLightSystem` unchanged
(`PlaneAlgo.system`): the system of a transparent variant is, definitionally, the system it
had before opacity was assembled, so no proof about a transparent variant changes. -/

/-- The **sight** of an opaque robot with the body `b`: a point robot sees another one when
no third robot lies on the open segment between them (`Plane.SeesOpaque`); a fat robot
(a unit disc) sees another one when the open segment between their centres meets no other
disc (`Survey.MutualVisibility.SeesFat`, the glossary's reading for unit discs). -/
def PlaneBody.sight (b : PlaneBody) {n : ℕ} (c : Config n) (i j : Fin n) : Prop :=
  match b with
  | .point => SeesOpaque c i j
  | .fat => Survey.MutualVisibility.SeesFat c i j

/-- Boundary-point sight applies only to a routed fat body. -/
def PlaneBody.sightWith (body : PlaneBody) (boundary : Bool) {n : ℕ}
    (c : Config n) (i j : Fin n) : Prop :=
  if boundary then
    match body with
    | .fat => SeesFatBoundary c i j
    | .point => body.sight c i j
  else body.sight c i j

/-- The sight used by the opaque Look of a variant. -/
abbrev PlaneAxes.sight (axes : PlaneAxes) {n : ℕ} (c : Config n) (i j : Fin n) : Prop :=
  axes.body.sightWith axes.fatBoundarySight c i j

-- `sightRobots`, `sightPositions`, `sightColoredRobots`: moved to `Assemble/Plane/Sight.lean`.

/-- The **opaque *Look***: the snapshot of `planeLightSystem`, built from the robots in
sight. -/
def sightLook (n : ℕ) (d : Multiplicity) (vis : Visibility) (a : Common.LightAccess) (c : ℕ)
    (sight : Config n → Fin n → Fin n → Prop) :
    PlaneAdv n → (Fin n → P × planeLight a c) → Fin n → planeSnapshot d a c n :=
  match a with
  | .none => fun adv cfg i =>
      ({ frame := adv.frames i
         own := (adv.frames i).toLocal (cfg i).1
         seen := Multiplicity.observe d
           (sightPositions vis sight (adv.frames i) (fun j => (cfg j).1) i) } : Snapshot d)
  | .own => fun adv cfg i =>
      ({ frame := adv.frames i
         own := (adv.frames i).toLocal (cfg i).1
         seen := Multiplicity.observe d
           (sightPositions vis sight (adv.frames i) (fun j => (cfg j).1) i)
         ownLight := some (cfg i).2
         othersLights := Multiplicity.observe d (0 : Multiset (P × Fin c)) } :
        LightSnapshot d (Fin c) n)
  | .others => fun adv cfg i =>
      ({ frame := adv.frames i
         own := (adv.frames i).toLocal (cfg i).1
         seen := Multiplicity.observe d
           (sightPositions vis sight (adv.frames i) (fun j => (cfg j).1) i)
         ownLight := none
         othersLights := Multiplicity.observe d
           (sightColoredRobots vis sight (adv.frames i) (fun j => (cfg j).1)
             (fun j => (cfg j).2) i) } : LightSnapshot d (Fin c) n)
  | .both => fun adv cfg i =>
      ({ frame := adv.frames i
         own := (adv.frames i).toLocal (cfg i).1
         seen := Multiplicity.observe d
           (sightPositions vis sight (adv.frames i) (fun j => (cfg j).1) i)
         ownLight := some (cfg i).2
         othersLights := Multiplicity.observe d
           (((adv.frames i).toLocal (cfg i).1, (cfg i).2) ::ₘ
             (sightColoredRobots vis sight (adv.frames i) (fun j => (cfg j).1)
               (fun j => (cfg j).2) i)) } : LightSnapshot d (Fin c) n)

/-- The **Look–Compute–Move system of the plane with a light and a sight**: the system
`planeLightSystem`, whose *Look* is the opaque one (`sightLook`). -/
def planeSightSystem (n : ℕ) (d : Multiplicity) (vis : Visibility) (mv : Movement)
    (a : Common.LightAccess) (c : ℕ) (sight : Config n → Fin n → Fin n → Prop) :
    System (Fin n) where
  Pos := P
  Light := planeLight a c
  Snap := planeSnapshot d a c n
  Act := P
  Adv := PlaneAdv n
  look := sightLook n d vis a c sight
  move := fun adv cfg i x => planeMove mv adv cfg i x

/-- **The opaque look reads the lights it may read**: the oblivious level. -/
theorem planeSightSystem_oblivious (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) (sight : Config n → Fin n → Fin n → Prop) :
    Common.LightConstraint .none (planeSightSystem n d vis mv .none 1 sight) := by
  intro adv c c' i hpos _
  have hc : c = c' := by
    funext j
    exact Prod.ext (hpos j) rfl
  rw [hc]

/-- **The opaque look reads the lights it may read**: the internal light (FSTA). -/
theorem planeSightSystem_fsta (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) (c : ℕ) (sight : Config n → Fin n → Fin n → Prop) :
    Common.LightConstraint .own (planeSightSystem n d vis mv .own c sight) := by
  intro adv cfg cfg' i hpos hlight
  have hown : (cfg i).2 = (cfg' i).2 := hlight i rfl
  have hp : (fun j => (cfg j).1) = (fun j => (cfg' j).1) := funext hpos
  show sightLook n d vis .own c sight adv cfg i = sightLook n d vis .own c sight adv cfg' i
  simp only [sightLook]
  rw [hp, hown, hpos i]

/-- **The opaque look reads the lights it may read**: the external light (FCOM). -/
theorem planeSightSystem_fcom (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) (c : ℕ) (sight : Config n → Fin n → Fin n → Prop) :
    Common.LightConstraint .others (planeSightSystem n d vis mv .others c sight) := by
  intro adv cfg cfg' i hpos hlight
  have hp : (fun j => (cfg j).1) = (fun j => (cfg' j).1) := funext hpos
  show sightLook n d vis .others c sight adv cfg i = sightLook n d vis .others c sight adv cfg' i
  simp only [sightLook]
  rw [hp, hpos i]
  congr 1
  congr 1
  unfold sightColoredRobots
  apply Multiset.map_congr rfl
  intro j hj
  have hj' : j ∈ sightRobots vis sight (fun j => (cfg' j).1) i := Finset.mem_val.mp hj
  have hne : j ≠ i := by
    simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj'
    exact hj'.1.1
  simp only [hlight j (Ne.symm hne)]

/-- **The opaque look reads the lights it may read**: the full light (LUMI). -/
theorem planeSightSystem_lumi (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) (c : ℕ) (sight : Config n → Fin n → Fin n → Prop) :
    Common.LightConstraint .both (planeSightSystem n d vis mv .both c sight) :=
  Common.lightConstraint_both _

/-- **Two robots never hide each other**: with two robots there is no third one on the
segment between them, so the robots in sight are the robots the visibility reaches, for
either body. -/
theorem sightRobots_two (vis : Visibility) (b : PlaneBody) (c : Config 2) (i : Fin 2) :
    sightRobots vis (fun c i j => PlaneBody.sight b c i j) c i = visibleRobots vis c i := by
  classical
  ext j
  simp only [sightRobots, Finset.mem_filter, and_iff_left_iff_imp]
  intro hj
  have hji : j ≠ i := by
    simp only [visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hj.1
  cases b with
  | point =>
      intro l hli hlj
      exfalso
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
  | fat =>
      intro l hli hlj
      exfalso
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all

/-- With two robots the positions in sight are the visible positions. -/
theorem sightPositions_two (vis : Visibility) (b : PlaneBody) (F : Frame) (c : Config 2)
    (i : Fin 2) :
    sightPositions vis (fun c i j => PlaneBody.sight b c i j) F c i = visiblePositions vis F c i := by
  unfold sightPositions visiblePositions
  rw [sightRobots_two]

/-- With two robots even boundary-point sight has no third disc to check. -/
theorem sightPositions_routed_two (vis : Visibility) (body : PlaneBody) (boundary : Bool)
    (F : Frame) (c : Config 2) (i : Fin 2) :
    sightPositions vis (fun c i j => body.sightWith boundary c i j) F c i =
      visiblePositions vis F c i := by
  cases boundary with
  | false => exact sightPositions_two vis body F c i
  | true =>
      cases body with
      | point => exact sightPositions_two vis .point F c i
      | fat =>
          change sightPositions vis (fun c i j => SeesFatBoundary c i j) F c i = _
          have hr : sightRobots vis (fun c i j => SeesFatBoundary c i j) c i =
              visibleRobots vis c i := by
            classical
            ext j
            simp only [sightRobots, Finset.mem_filter, and_iff_left_iff_imp]
            intro hj
            have hji := (Finset.mem_filter.mp hj).2.1
            obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := c i) (r := 1)).2 zero_le_one
            obtain ⟨q, hq⟩ := (NormedSpace.sphere_nonempty (x := c j) (r := 1)).2 zero_le_one
            refine ⟨p, hp, q, hq, ?_⟩
            intro l hli hlj
            exfalso
            fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
          unfold sightPositions visiblePositions
          rw [hr]

/-- With two robots the coloured robots in sight are the visible coloured robots. -/
theorem sightColoredRobots_two {L : Type} (vis : Visibility) (b : PlaneBody) (F : Frame)
    (c : Config 2) (light : Fin 2 → L) (i : Fin 2) :
    sightColoredRobots vis (fun c i j => PlaneBody.sight b c i j) F c light i =
      visibleColoredRobots vis F c light i := by
  unfold sightColoredRobots visibleColoredRobots
  rw [sightRobots_two]

/-- The **system** of an algorithm: the plane's system under the axes, with the
light of the algorithm.  For the oblivious value it is the plain system of
`Plane/LCM.lean`: the light type is then the unit type, that is, the robots
carry no light at all.

The *Look* reads the **opacity** axis (5 Nov 2026): transparent robots see every robot
the visibility reaches (the *Look* of `planeLightSystem`, unchanged), opaque robots see
only the robots in sight (`sightLook`, with the routed sight, `PlaneAxes.sight`).  The
other fields are those of `planeLightSystem`, so a transparent system is definitionally
`planeLightSystem` (`PlaneAlgo.system_transparent`). -/
def PlaneAlgo.system (axes : PlaneAxes) (alg : PlaneAlgo axes k) : System (Fin k) where
  Pos := P
  Light := planeLight (axes.memory.access) alg.c
  Snap := planeSnapshot (axes.multiplicity.level) (axes.memory.access) alg.c k
  Act := P
  Adv := PlaneAdv k
  look := match axes.opacity with
    | .transparent => (planeLightSystem k (axes.multiplicity.level) (axes.visibility.visibility)
        (axes.movement.movement) (axes.memory.access) alg.c).look
    | .opaque => sightLook k (axes.multiplicity.level) (axes.visibility.visibility)
        (axes.memory.access) alg.c (fun c i j => axes.sight c i j)
  move := fun adv cfg i x => planeMove (axes.movement.movement) adv cfg i x

/-- **A transparent system is the system of `Plane/LCM.lean`.** -/
theorem PlaneAlgo.system_transparent {axes : PlaneAxes} (alg : PlaneAlgo axes k)
    (h : axes.opacity = .transparent) :
    PlaneAlgo.system axes alg = planeLightSystem k (axes.multiplicity.level)
      (axes.visibility.visibility) (axes.movement.movement) (axes.memory.access) alg.c := by
  cases axes with
  | mk body scheduler memory frames movement multiplicity visibility opacity faults
      faultBudget algorithm ids crashAllButOne recorded connectedGatheringStart connectedGatheringStart_valid atomicAsync =>
    cases h
    rfl

/-- **An opaque system is the system with the sight of the body.** -/
theorem PlaneAlgo.system_opaque {axes : PlaneAxes} (alg : PlaneAlgo axes k)
    (h : axes.opacity = .opaque) :
    PlaneAlgo.system axes alg = planeSightSystem k (axes.multiplicity.level)
      (axes.visibility.visibility) (axes.movement.movement) (axes.memory.access) alg.c
      (fun c i j => axes.sight c i j) := by
  cases axes with
  | mk body scheduler memory frames movement multiplicity visibility opacity faults
      faultBudget algorithm ids crashAllButOne recorded connectedGatheringStart connectedGatheringStart_valid atomicAsync =>
    cases h
    rfl

/-- **The look of a transparent system** is the look of `planeLightSystem`. -/
theorem PlaneAlgo.look_transparent {axes : PlaneAxes} (alg : PlaneAlgo axes k)
    (h : axes.opacity = .transparent) :
    (PlaneAlgo.system axes alg).look = (planeLightSystem k (axes.multiplicity.level)
      (axes.visibility.visibility) (axes.movement.movement) (axes.memory.access) alg.c).look := by
  cases axes with
  | mk body scheduler memory frames movement multiplicity visibility opacity faults
      faultBudget algorithm ids crashAllButOne recorded connectedGatheringStart connectedGatheringStart_valid atomicAsync =>
    cases h
    rfl

/-- **The look of an opaque system** is the opaque look, with the sight of the body. -/
theorem PlaneAlgo.look_opaque {axes : PlaneAxes} (alg : PlaneAlgo axes k)
    (h : axes.opacity = .opaque) :
    (PlaneAlgo.system axes alg).look = sightLook k (axes.multiplicity.level)
      (axes.visibility.visibility) (axes.memory.access) alg.c
      (fun c i j => axes.sight c i j) := by
  cases axes with
  | mk body scheduler memory frames movement multiplicity visibility opacity faults
      faultBudget algorithm ids crashAllButOne recorded connectedGatheringStart connectedGatheringStart_valid atomicAsync =>
    cases h
    rfl

/-- The **algorithm** of the engine that the program of `alg` induces. -/
def PlaneAlgo.algorithm (axes : PlaneAxes) (alg : PlaneAlgo axes k) :
    Algorithm (PlaneAlgo.system axes alg) (planeState (axes.memory)) where
  init := alg.init
  initLight := alg.initLight
  compute := fun _ snap => alg.compute (planeSnapshot.view (axes.memory.access) snap)

/-- The **run** of an algorithm: a relaxed execution of the plane's system under
the axes.  The relaxed execution is the one of `Common/Faults.lean`: the correct
robots follow the algorithm, the faulty ones are free. -/
abbrev PlaneRun (axes : PlaneAxes) (alg : PlaneAlgo axes k) :=
  RelaxedExecution (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg)

/-- The **initial configuration** of a run: the robots of the instance, at the
positions of the instance, with the initial colour and the initial state of the
algorithm.  The hypothesis says that the team of the instance is the team of the
algorithm, and the positions are cast along the equality of the two teams. -/
def PlaneInstance.initialConf (axes : PlaneAxes) (alg : PlaneAlgo axes k)
    {k' : ℕ} (h : k' = k) (w : PlaneInstance k') :
    Configuration (PlaneAlgo.system axes alg) (planeState (axes.memory)) :=
  fun i => ((w.start (Fin.cast h.symm i), alg.initLight), alg.init)

/-! ## The constraints the axes impose on a run -/

/-- The **asynchronous** constraint on a run: the run is the trace, at the round
boundaries, of a **fair** asynchronous execution.

The semantics is the one of the shared bridge (`MobilityMatters.Common.Async`):
an asynchronous execution is a sequence of atomic events -- *Look*, *Compute* and
*Move*, the *Move* applying the action the robot computed from its last
snapshot, which may be stale -- and it is **fair** when every robot completes
infinitely many cycles.  The round-based executions are special cases of the
asynchronous model: the expansion of a round execution is an asynchronous
execution with the same configurations at the round boundaries
(`Execution.toAsync_conf`), and the expansion of a **fair** round schedule is a
**fair** asynchronous execution (`Execution.toAsync_fair`).

The two conditions are the ones the model needs.  The first -- the fairness of
the round schedule, that is, every robot is activated in infinitely many rounds
-- is what rules out the *frozen* execution, in which nobody is ever activated
(`PlaneAsync.frozen_not_admitted`): the empty schedule is not fair.  The second
says that the run is the trace of a fair asynchronous execution, that is, that
the semantics of the variant is the asynchronous one and not the round-based
one. -/
def PlaneAsync.holdsRun {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (e : PlaneRun axes alg) : Prop :=
  e.sched.Fair ∧
    ∃ (ae : Async.AsyncExecution (PlaneAlgo.system axes alg)
        (PlaneAlgo.algorithm axes alg)),
      ae.Fair ∧ (∀ t, (ae.state (Async.roundStart (ι := Fin k) t)).conf = e.conf t)

/-- The asynchronous constraint of the plane is the **shared** one: the run is the
trace of a fair asynchronous execution (`Async.IsFairTrace`), and the round
schedule is fair.  The two conditions are the ones of `PlaneAsync.holdsRun`. -/
theorem PlaneAsync.holdsRun_iff {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (e : PlaneRun axes alg) :
    PlaneAsync.holdsRun e ↔
      e.sched.Fair ∧ Async.IsFairTrace (PlaneAlgo.algorithm axes alg) e.conf :=
  Iff.rfl

/-- The **events** of an asynchronous execution in which every robot acts: the
events alternate *Look*, *Compute* and *Move*, robot by robot, so that the
robot `i` acts in the rounds `i, i + k, i + 2k, …`. -/
def planeAsyncEvents (k : ℕ) (hk : 0 < k) : ℕ → Async.Event (Fin k) :=
  fun t => match t % 3 with
    | 0 => .look ⟨(t / 3) % k, Nat.mod_lt _ hk⟩
    | 1 => .compute ⟨(t / 3) % k, Nat.mod_lt _ hk⟩
    | _ => .move ⟨(t / 3) % k, Nat.mod_lt _ hk⟩

/-- The events of the plane are the **shared** round-robin events
(`Async.roundRobin`): the two copies of the generator are the same function. -/
theorem planeAsyncEvents_eq_roundRobin {k : ℕ} (hk : 0 < k) :
    planeAsyncEvents k hk = Async.roundRobin k hk := rfl

/-- The **asynchronous execution** in which every robot acts: the events are
those of `planeAsyncEvents`, and the adversary's choice is the same at every
event -- the identity frame of every robot, and the destination itself. -/
def planeAsyncExecution {axes : PlaneAxes} {alg : PlaneAlgo axes k} (hk : 0 < k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState (axes.memory))) :
    Async.AsyncExecution (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) where
  c₀ := c₀
  ev := planeAsyncEvents k hk
  adv := fun _ => ⟨fun _ => Plane.compassFrame, fun _ => 1⟩

/-- The robot `i` **looks** at the event `3 * m`. -/
theorem planeAsyncEvents_look {k : ℕ} (hk : 0 < k) (i : Fin k) (m : ℕ)
    (hm : m % k = i.val) : planeAsyncEvents k hk (3 * m) = .look i := by
  have hmod : (3 * m) % 3 = 0 := by omega
  have hdiv : (3 * m) / 3 = m := by omega
  simp only [planeAsyncEvents, hmod, hdiv, hm]

/-- The robot `i` **computes** at the event `3 * m + 1`. -/
theorem planeAsyncEvents_compute {k : ℕ} (hk : 0 < k) (i : Fin k) (m : ℕ)
    (hm : m % k = i.val) : planeAsyncEvents k hk (3 * m + 1) = .compute i := by
  have hmod : (3 * m + 1) % 3 = 1 := by omega
  have hdiv : (3 * m + 1) / 3 = m := by omega
  simp only [planeAsyncEvents, hmod, hdiv, hm]

/-- The robot `i` **moves** at the event `3 * m + 2`. -/
theorem planeAsyncEvents_move {k : ℕ} (hk : 0 < k) (i : Fin k) (m : ℕ)
    (hm : m % k = i.val) : planeAsyncEvents k hk (3 * m + 2) = .move i := by
  have hmod : (3 * m + 2) % 3 = 2 := by omega
  have hdiv : (3 * m + 2) / 3 = m := by omega
  simp only [planeAsyncEvents, hmod, hdiv, hm]

/-- The robot `i` **acts infinitely often** in the events of `planeAsyncEvents`:
it looks, computes and moves at infinitely many events. -/
theorem planeAsyncEvents_acts_often {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (∀ T, ∃ t ≥ T, planeAsyncEvents k hk t = .look i) ∧
      (∀ T, ∃ t ≥ T, planeAsyncEvents k hk t = .compute i) ∧
      (∀ T, ∃ t ≥ T, planeAsyncEvents k hk t = .move i) := by
  have hil : i.val < k := i.isLt
  have hk1 : 1 ≤ k := by omega
  have hstep : ∀ T : ℕ, ∃ m : ℕ, T ≤ m ∧ m % k = i.val := by
    intro T
    have h2 : T ≤ k * T := by
      have := Nat.mul_le_mul_right T hk1
      simpa using this
    have h3 : T ≤ i.val + T * k := by linarith
    refine ⟨i.val + T * k, by linarith, ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hil]
  refine ⟨?_, ?_, ?_⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    refine ⟨3 * m, by omega, planeAsyncEvents_look hk i m hm'⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    refine ⟨3 * m + 1, by omega, planeAsyncEvents_compute hk i m hm'⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    refine ⟨3 * m + 2, by omega, planeAsyncEvents_move hk i m hm'⟩

/-- The execution of `planeAsyncExecution` is **fair**: every robot looks,
computes and moves infinitely often.

This is the fairness of the asynchronous model: no robot is starved. -/
theorem planeAsyncExecution_fair {axes : PlaneAxes} {alg : PlaneAlgo axes k} (hk : 0 < k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState (axes.memory))) :
    (planeAsyncExecution hk c₀).Fair := by
  intro i
  obtain ⟨hl, hc, hm⟩ := planeAsyncEvents_acts_often hk i
  exact ⟨hl, hc, hm⟩

/-- The **initial configuration** of the asynchronous execution of the sanity
check: all the robots at the origin. -/
def planeAsyncStart {axes : PlaneAxes} {alg : PlaneAlgo axes k} :
    Configuration (PlaneAlgo.system axes alg) (planeState (axes.memory)) :=
  fun _ => ((!₂[0, 0], alg.initLight), alg.init)

/-- **An asynchronous execution in which every robot acts exists**: the execution
of `planeAsyncExecution` is fair, so every robot looks, computes and moves
infinitely often.

What it rules out: that the asynchronous semantics of the plane is vacuous --
that there is no execution at all in which the robots act, and that the *frozen*
execution, in which nobody is ever activated, is the only one the model admits
(`PlaneAsync.frozen_not_admitted`). -/
theorem planeAsync_execution_exists {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (hk : 0 < k) :
    ∃ (ae : Async.AsyncExecution (PlaneAlgo.system axes alg)
        (PlaneAlgo.algorithm axes alg)),
      ae.Fair ∧ (∀ i, ∃ t, ae.ev t = .move i) := by
  refine ⟨planeAsyncExecution hk planeAsyncStart, planeAsyncExecution_fair hk planeAsyncStart, ?_⟩
  intro i
  have hil : i.val < k := i.isLt
  refine ⟨3 * i.val + 2, ?_⟩
  exact planeAsyncEvents_move hk i i.val (Nat.mod_eq_of_lt hil)

/-- **The frozen execution is not admitted**: a run in which nobody is ever
activated -- the schedule is empty in every round -- does not satisfy the
asynchronous constraint of the model.

What it rules out: that the `async` value of the scheduler axis admits the
*frozen* execution, in which the configuration never changes.  Such a run is
admitted by the round-based executions with an unconstrained schedule, and it is
what makes a claim of the form "the robots deploy themselves" vacuous: a program
that starts already deployed and never moves would satisfy it.  The fairness of
the round schedule rules it out: the empty schedule is not fair. -/
theorem PlaneAsync.frozen_not_admitted {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (hk : 0 < k) (e : PlaneRun axes alg) (hfrozen : e.sched = fun _ => ∅) :
    ¬ PlaneAsync.holdsRun e := by
  intro h
  have hfair : e.sched.Fair := h.1
  obtain ⟨t', ht', hmem⟩ := hfair ⟨0, Nat.zero_lt_of_lt hk⟩ 0
  rw [hfrozen] at hmem
  simp at hmem

/-! ## The epochs of a round schedule (moved from the time section of the engine) -/

/-- An **epoch** of a round schedule: the rounds `s, …, u - 1` in which every robot is
activated at least once. -/
def RoundEpoch (σ : RoundSchedule (Fin k)) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i, ∃ r, s ≤ r ∧ r < u ∧ i ∈ σ r

/-- The rounds `s, …, t - 1` contain **`m` consecutive epochs** of the schedule. -/
def EpochsBetween (σ : RoundSchedule (Fin k)) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, RoundEpoch σ s u ∧ EpochsBetween σ m u t

/-- `m + 1` consecutive epochs contain `m`. -/
theorem EpochsBetween.pred {σ : RoundSchedule (Fin k)} :
    ∀ {m s t : ℕ}, EpochsBetween σ (m + 1) s t → EpochsBetween σ m s t
  | 0, _, _, ⟨_, hu, hut⟩ => hu.1.trans hut
  | _ + 1, _, _, ⟨u, hu, hrest⟩ => ⟨u, hu, EpochsBetween.pred hrest⟩

/-- Fewer epochs are contained in the same rounds. -/
theorem EpochsBetween.mono {σ : RoundSchedule (Fin k)} {m m' s t : ℕ} (hm : m ≤ m')
    (h : EpochsBetween σ m' s t) : EpochsBetween σ m s t := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.pred

/-- Rounds that contain epochs are an interval: `s ≤ t`. -/
theorem EpochsBetween.le {σ : RoundSchedule (Fin k)} :
    ∀ {m s t : ℕ}, EpochsBetween σ m s t → s ≤ t
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨_, hu, hrest⟩ => hu.1.trans hrest.le

/-- **Under FSYNC an epoch is a round**: with at least one robot, the rounds `s, …,
t - 1` of the fully synchronous schedule contain `m` epochs exactly when there are at
least `m` of them. -/
theorem epochsBetween_fsync_iff {σ : RoundSchedule (Fin k)} (hk : 0 < k)
    (hσ : ∀ t, σ t = Set.univ) : ∀ {m s t : ℕ}, EpochsBetween σ m s t ↔ s + m ≤ t
  | 0, s, t => by simp [EpochsBetween]
  | m + 1, s, t => by
    constructor
    · rintro ⟨u, ⟨hsu, hall⟩, hrest⟩
      obtain ⟨r, hsr, hru, -⟩ := hall ⟨0, hk⟩
      have := (epochsBetween_fsync_iff hk hσ (m := m) (s := u) (t := t)).1 hrest
      omega
    · intro h
      refine ⟨s + 1, ⟨by omega, fun i => ⟨s, le_rfl, by omega, by rw [hσ]; trivial⟩⟩, ?_⟩
      exact (epochsBetween_fsync_iff hk hσ).2 (by omega)

/-- **Under a fair schedule every epoch ends**: from every round, some later round closes
an epoch. -/
theorem exists_roundEpoch {σ : RoundSchedule (Fin k)} (hfair : σ.Fair) (s : ℕ) :
    ∃ u, RoundEpoch σ s u := by
  classical
  let r : Fin k → ℕ := fun i => Classical.choose (hfair i s)
  have hr : ∀ i, r i ≥ s ∧ i ∈ σ (r i) := fun i => Classical.choose_spec (hfair i s)
  refine ⟨max s ((Finset.univ.sup r) + 1), le_max_left _ _, fun i => ⟨r i, (hr i).1, ?_, (hr i).2⟩⟩
  have : r i ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ i)
  omega

/-- **Under a fair schedule any number of epochs ends.** -/
theorem exists_epochsBetween {σ : RoundSchedule (Fin k)} (hfair : σ.Fair) :
    ∀ m s, ∃ t, EpochsBetween σ m s t
  | 0, s => ⟨s, le_rfl⟩
  | m + 1, s => by
    obtain ⟨u, hu⟩ := exists_roundEpoch hfair s
    obtain ⟨t, ht⟩ := exists_epochsBetween hfair m u
    exact ⟨t, u, hu, ht⟩

end

end MobilityMatters.Assemble.Plane
