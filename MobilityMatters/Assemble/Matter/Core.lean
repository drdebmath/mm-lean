module

public import MobilityMatters.Basic
public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# Programmable matter: the core (the names)

The names the model class *programmable matter* shares: the value types of the axes the
engine reads (with the ids the survey records and their levels), the record `MatterAxes` of a
variant, the families, the measures and the goal record, and `axesToAssumptions`, which writes
the assumptions of a variant down as the survey records them.  Moved verbatim (full names
unchanged) from `Assemble/Matter.lean` on 13 Nov 2026, for the split of the engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`).  The **meaning** of each value is in its
own file under `Assemble/Matter/Assumptions/`; the old engine's readings by `match` stay in
`Assemble/Matter.lean`, which is now the reference of `Assemble/Matter/SplitCheck.lean`.
-/

namespace MobilityMatters.Assemble.Matter

open MobilityMatters.Formalization
open AtlasAxis

/-- The **orientation** axis: what the particles agree about on the lattice.

Each particle labels its six incident directions in its own order, starting
anywhere; the axis says how much the particles agree
(`data/models/programmable-matter.json`, §axes `orientation`).

| value | the component of `MobilityMatters.Matter` that models it |
|---|---|
| `none` | `Matter.NoOrientation`: no common orientation and no chirality |
| `chirality` | `Matter.CommonChirality`: the particles agree on the clockwise order |
| `direction` | `Matter.CommonDirection`: the particles agree on one lattice direction |
| `full` | `Matter.FullOrientation`: the particles agree on all six directions | -/
inductive Orientation where
  /-- no common orientation and no chirality -/
  | none
  /-- common chirality -/
  | chirality
  /-- a common direction, no chirality -/
  | direction
  /-- a full common orientation (a compass) -/
  | full
  deriving DecidableEq, Repr

instance : AtlasAxis Orientation where
  level := fun o => match o with
    | .none => 0 | .chirality => 1 | .direction => 1 | .full => 2
  none := .none
  level_eq_zero_iff := by intro o; cases o <;> decide

/-- The id the survey records for a value of the orientation axis. -/
def Orientation.id : Orientation → String
  | .none => "none" | .chirality => "chirality" | .direction => "direction" | .full => "full"

/-- The **scheduler** axis: how the particles are activated.

| value | the component of `MobilityMatters.Matter` that models it |
|---|---|
| `weak` | `Matter.WeakScheduler`: the activations need not be atomic |
| `strong` | `Matter.StrongScheduler`: atomic activations under a fair adversary |
| `sequential` | `Matter.SequentialScheduler`: at most one particle is active at a time | -/
inductive Scheduler where
  /-- weak scheduler -/
  | weak
  /-- strong scheduler -/
  | strong
  /-- sequential scheduler -/
  | sequential
  deriving DecidableEq, Repr

instance : AtlasAxis Scheduler where
  level := fun s => match s with
    | .weak => 0 | .strong => 1 | .sequential => 2
  none := .weak
  level_eq_zero_iff := by intro s; cases s <;> decide

/-- The id the survey records for a value of the scheduler axis. -/
def Scheduler.id : Scheduler → String
  | .weak => "weak" | .strong => "strong" | .sequential => "sequential"

/-- The **activation** axis (the family `scattering-amoebots`): when a particle may be
activated.

| value | the component of `MobilityMatters.Matter` that models it |
|---|---|
| `adversarial` | the scheduler of the setting decides, fairly, when each particle is activated: the condition of the **scheduler** axis, unchanged |
| `eventDriven` | `Matter.EventDrivenAsync`: a contracted particle with no neighbour is not activated, and an awake particle is activated later (ED-Async of [Navarra2025Scattering]) | -/
inductive Activation where
  /-- adversarial activation -/
  | adversarial
  /-- event-driven activation -/
  | eventDriven
  deriving DecidableEq, Repr

instance : AtlasAxis Activation where
  level := fun a => match a with
    | .adversarial => 0 | .eventDriven => 1
  none := .adversarial
  level_eq_zero_iff := by intro a; cases a <;> decide

/-- The id the survey records for a value of the activation axis. -/
def Activation.id : Activation → String
  | .adversarial => "adversarial" | .eventDriven => "event-driven"

/-- The **memory** axis: how much the particles remember.

| value | the component of `MobilityMatters.Matter` that models it |
|---|---|
| `oblivious` | `Matter.ObliviousRule`: the action is a function of the view alone (SILBOT) |
| `constant` | `Matter.ConstantMemoryRule`: a finite state set, and one flag per incident edge | -/
inductive Memory where
  /-- oblivious, silent particles (SILBOT) -/
  | oblivious
  /-- constant memory and local communication -/
  | constant
  deriving DecidableEq, Repr

instance : AtlasAxis Memory where
  level := fun m => match m with
    | .oblivious => 0 | .constant => 1
  none := .oblivious
  level_eq_zero_iff := by intro m; cases m <;> decide

/-- The id the survey records for a value of the memory axis. -/
def Memory.id : Memory → String
  | .oblivious => "oblivious" | .constant => "constant"

/-- The **algorithm** axis: the randomness of the program of the particles.

| value | the component of `MobilityMatters.Matter` that models it |
|---|---|
| `deterministic` | `Matter.DeterministicRule`: no random choices |
| `randomized` | `Matter.RandomizedRule`: the particles flip fair coins | -/
inductive Randomness where
  /-- deterministic -/
  | deterministic
  /-- randomized -/
  | randomized
  deriving DecidableEq, Repr

instance : AtlasAxis Randomness where
  level := fun r => match r with
    | .deterministic => 0 | .randomized => 1
  none := .deterministic
  level_eq_zero_iff := by intro r; cases r <;> decide

/-- The id the survey records for a value of the algorithm axis. -/
def Randomness.id : Randomness → String
  | .deterministic => "deterministic" | .randomized => "randomized"

/-- The **shape** axis: the shape the particles start in.

| value | the component of `MobilityMatters.Matter` that models it |
|---|---|
| `holes` | `Matter.ConnectedShape`: the occupied nodes induce a connected subgraph |
| `simply-connected` | `Matter.SimplyConnectedShape`: connected, and no empty node is enclosed |
| `any` | No restriction on the shape of the initial placement | -/
inductive Shape where
  /-- connected, holes allowed -/
  | holes
  /-- simply connected (no holes) -/
  | simplyConnected
  /-- any initial shape -/
  | any
  deriving DecidableEq, Repr

instance : AtlasAxis Shape where
  level := fun s => match s with
    | .holes => 0 | .simplyConnected => 1 | .any => 2
  none := .holes
  level_eq_zero_iff := by intro s; cases s <;> decide

/-- The id the survey records for a value of the shape axis. -/
def Shape.id : Shape → String
  | .holes => "holes" | .simplyConnected => "simply-connected"
  | .any => "any"

/-- The **connectivity** axis: whether the system must stay connected.

| value | the component of `MobilityMatters.Matter` that models it |
|---|---|
| `connected` | `Matter.StaysConnected`: at every time the occupied nodes are connected |
| `may-disconnect` | `Matter.ConnectedAtEnds`: connected at the beginning and at the end |
| `free` | No connectivity condition | -/
inductive Connectivity where
  /-- the system must stay connected -/
  | connected
  /-- the system may disconnect temporarily -/
  | mayDisconnect
  /-- no connectivity condition -/
  | free
  deriving DecidableEq, Repr

instance : AtlasAxis Connectivity where
  level := fun c => match c with
    | .connected => 0 | .mayDisconnect => 1 | .free => 2
  none := .connected
  level_eq_zero_iff := by intro c; cases c <;> decide

/-- The id the survey records for a value of the connectivity axis. -/
def Connectivity.id : Connectivity → String
  | .connected => "connected" | .mayDisconnect => "may-disconnect"
  | .free => "free"

/-- The **mechanism** axis of the family `centralised-transformations`: how a
module may move ([Michail2019Transformation], §2).

| value | the component of `MobilityMatters.Problems` that models it |
|---|---|
| `rotation` | `Problems.RotationMove`: the module rotates 90° around an adjacent module |
| `sliding` | `Problems.RotationOrSlidingMove`: it may also slide one cell along a line of modules | -/
inductive Mechanism where
  /-- rotation only -/
  | rotation
  /-- rotation and sliding -/
  | sliding
  deriving DecidableEq, Repr

instance : AtlasAxis Mechanism where
  level := fun m => match m with
    | .rotation => 0 | .sliding => 1
  none := .rotation
  level_eq_zero_iff := by intro m; cases m <;> decide

/-- The id the survey records for a value of the mechanism axis. -/
def Mechanism.id : Mechanism → String
  | .rotation => "rotation" | .sliding => "sliding"

/-- The **space** axis of the family `hybrid-shape-formation`: the space the
tiles live in ([Gmyr2020Tile], §2).

| value | the component of `MobilityMatters.Problems` that models it |
|---|---|
| `3d` | `Problems.FCCNode`: the tiles occupy the nodes of the face-centred cubic lattice |
| `2d` | `Problems.triToFCC`: the triangular lattice, embedded in the fcc lattice | -/
inductive Space where
  /-- three dimensions -/
  | threeD
  /-- two dimensions -/
  | twoD
  deriving DecidableEq, Repr

instance : AtlasAxis Space where
  level := fun s => match s with
    | .threeD => 0 | .twoD => 1
  none := .threeD
  level_eq_zero_iff := by intro s; cases s <;> decide

/-- The id the survey records for a value of the space axis. -/
def Space.id : Space → String
  | .threeD => "3d" | .twoD => "2d"

/-- The **movement** axis of the family `leader-election-amoebots`: whether the
particles may move at all ([Chalopin2026Stationary], §2).

| value | the component of `MobilityMatters.Problems` that models it |
|---|---|
| `stationary` | `Problems.Stationary`: no particle ever expands or contracts |
| `moving` | `Problems.Moving`: the particles may expand and contract | -/
inductive Movement where
  /-- stationary: the particles never move -/
  | stationary
  /-- moving: the particles may move -/
  | moving
  deriving DecidableEq, Repr

instance : AtlasAxis Movement where
  level := fun m => match m with
    | .stationary => 0 | .moving => 1
  none := .stationary
  level_eq_zero_iff := by intro m; cases m <;> decide

/-- The id the survey records for a value of the movement axis. -/
def Movement.id : Movement → String
  | .stationary => "stationary" | .moving => "moving"

/-! ## The axes of a variant -/

/-- The **axes** of a variant of a family of programmable matter: one field per
axis.  The value of each field is one of the inductive types above, and names the
component of the repository that models it. -/
structure MatterAxes where
  /-- the orientation: what the particles agree about on the lattice -/
  orientation : Orientation
  /-- the scheduler: how the particles are activated -/
  scheduler : Scheduler
  /-- the memory: how much the particles remember -/
  memory : Memory
  /-- the randomness of the algorithm -/
  algorithm : Randomness
  /-- the shape the particles start in -/
  shape : Shape
  /-- the connectivity during the execution -/
  connectivity : Connectivity
  /-- the mechanism: how a module may move (the family `centralised-transformations`) -/
  mechanism : Mechanism
  /-- the space the tiles live in (the family `hybrid-shape-formation`) -/
  space : Space
  /-- whether the particles may move (the family `leader-election-amoebots`) -/
  movement : Movement
  /-- when a particle may be activated (the family `scattering-amoebots`); the default is
  the adversarial activation of every other variant -/
  activation : Activation := .adversarial
  /-- the **fault budget** of the variant: the number of particles that may
  misbehave.  It is a parameter of the **variant**, and not of the instance:
  the instance of an amoebot family carries no fault at all. -/
  faultBudget : ℕ := 0
  /-- the budget is **consistent with the model**: the amoebot model is
  **fault-free** -- the particles are correct, and the engine of
  `Common/Round.lean` has no fault mechanism -- so the budget of the variant is
  `0`, and no instance of it asks for a fault. -/
  faultsConsistent : faultBudget = 0

/-! ## The family, its goal and its measure -/

/-- The **families** of the model *programmable matter*: the survey's problems
whose model is `programmable-matter`. -/
inductive MatterFamily where
  /-- `alignment-amoebots` -/
  | alignment
  /-- `bridging-amoebots` -/
  | bridging
  /-- `centralised-transformations` -/
  | centralisedTransformations
  /-- `coating-amoebots` -/
  | coating
  /-- `compression-amoebots` -/
  | compression
  /-- `convex-hull-amoebots` -/
  | convexHull
  /-- `energy-distribution-amoebots` -/
  | energyDistribution
  /-- `hybrid-shape-formation` -/
  | hybridShapeFormation
  /-- `leader-election-amoebots` -/
  | leaderElection
  /-- `scattering-amoebots` -/
  | scattering
  /-- `separation-amoebots` -/
  | separation
  /-- `shape-formation-amoebots` -/
  | shapeFormation
  deriving DecidableEq, Repr

/-- The id the survey records for a family: the id of its problem. -/
def MatterFamily.id : MatterFamily → String
  | .alignment => "alignment-amoebots"
  | .bridging => "bridging-amoebots"
  | .centralisedTransformations => "centralised-transformations"
  | .coating => "coating-amoebots"
  | .compression => "compression-amoebots"
  | .convexHull => "convex-hull-amoebots"
  | .energyDistribution => "energy-distribution-amoebots"
  | .hybridShapeFormation => "hybrid-shape-formation"
  | .leaderElection => "leader-election-amoebots"
  | .scattering => "scattering-amoebots"
  | .separation => "separation-amoebots"
  | .shapeFormation => "shape-formation-amoebots"

/-- The **axes the family reads**: the six axes of the model *programmable
matter*, plus the axis of the family itself when it has one.  The two families
that ignore the six axes of the model (`ignore_axes` in the survey's data) read
only their own axis. -/
def MatterFamily.axes : MatterFamily → List String
  | .centralisedTransformations => ["mechanism"]
  | .hybridShapeFormation => ["space"]
  | .leaderElection =>
      ["algorithm", "connectivity", "memory", "movement", "orientation", "scheduler", "shape"]
  | .scattering =>
      ["activation", "algorithm", "connectivity", "memory", "orientation", "scheduler", "shape"]
  | _ => ["algorithm", "connectivity", "memory", "orientation", "scheduler", "shape"]

/-- The **axes the family records for every variant**, whatever their value: the
**memory** and the **scheduler** of every amoebot family (the `axis_order` of the
survey's data puts them first, and no variant omits them), the **movement** of
the leader-election family, and the own axis of the two families that ignore the
six axes of the model. -/
def MatterFamily.fixedAxes : MatterFamily → List String
  | .centralisedTransformations => ["mechanism"]
  | .hybridShapeFormation => ["space"]
  | .leaderElection => ["memory", "movement", "scheduler"]
  | _ => ["memory", "scheduler"]

/-- The **measure** a family of the model is scored by.  The survey records the
**time** ("asynchronous rounds") and the **moves** ("total expansions and
contractions (work)") for the amoebot families. -/
inductive MatterMeasure where
  /-- the time: the number of asynchronous rounds -/
  | rounds
  /-- the work: the total number of expansions and contractions -/
  | moves
  deriving DecidableEq, Repr

/-- The **goal** of a family, with the measure the family is scored by. -/
structure MatterGoal where
  /-- the family -/
  family : MatterFamily
  /-- the measure -/
  measure : MatterMeasure

/-! ## The assumptions of a variant -/

/-- The assumption of an axis, when the family records it.  The axes the family
fixes are always recorded; the other axes the family reads are recorded only
when the variant departs from the level-0 value of the axis. -/
def recorded (family : MatterFamily) (axis : String) (value default : String) : Assumptions :=
  if axis ∈ family.fixedAxes then [(axis, value)]
  else if axis ∈ family.axes ∧ value ≠ default then [(axis, value)]
  else []

/-- The **assumptions** of a variant: the axes the variant fixes, written down
in the order the survey records them (the alphabetical order of the axis names).

The rule is the one of the survey's data: the **memory** and the **scheduler** of
every amoebot family are always recorded, the **movement** of the
leader-election family is always recorded, the own axis of the two families that
ignore the six axes of the model is always recorded, and the other axes are
recorded only when the variant departs from the level-0 value of the axis. -/
def axesToAssumptions (axes : MatterAxes) (goal : MatterGoal) : Assumptions :=
  recorded goal.family "activation" (Activation.id axes.activation)
      (Activation.id .adversarial) ++
    recorded goal.family "algorithm" (Randomness.id axes.algorithm)
      (Randomness.id .deterministic) ++
    recorded goal.family "connectivity" (Connectivity.id axes.connectivity)
      (Connectivity.id (if goal.family = .scattering then .free else .connected)) ++
    recorded goal.family "mechanism" (Mechanism.id axes.mechanism)
      (Mechanism.id .rotation) ++
    recorded goal.family "memory" (Memory.id axes.memory) (Memory.id .oblivious) ++
    recorded goal.family "movement" (Movement.id axes.movement) (Movement.id .stationary) ++
    recorded goal.family "orientation" (Orientation.id axes.orientation)
      (Orientation.id .none) ++
    recorded goal.family "scheduler" (Scheduler.id axes.scheduler) (Scheduler.id .weak) ++
    recorded goal.family "shape" (Shape.id axes.shape) (Shape.id (if goal.family = .scattering then .any else .holes)) ++
    recorded goal.family "space" (Space.id axes.space) (Space.id .threeD)

/-- The goal of the family `leader-election-amoebots`: the time, that is, the
number of asynchronous rounds the election takes. -/
def leaderElectionGoal : MatterGoal where
  family := .leaderElection
  measure := .rounds

/-- The goal of the family `shape-formation-amoebots`: the time, that is, the
number of asynchronous rounds the formation takes. -/
def shapeFormationGoal : MatterGoal where
  family := .shapeFormation
  measure := .rounds

/-- The goal of the family `centralised-transformations`: the number of moves of
the transformation. -/
def centralisedGoal : MatterGoal where
  family := .centralisedTransformations
  measure := .moves

/-- The goal of the family `scattering-amoebots`: the time, that is, the number
of asynchronous rounds the scattering takes. -/
def scatteringGoal : MatterGoal where
  family := .scattering
  measure := .rounds
end MobilityMatters.Assemble.Matter
