module

public import MobilityMatters.Search.Domains
public import MobilityMatters.Search.PolygonPoints
public import MobilityMatters.Search.TriangleSides
public import MobilityMatters.Formalization.Framework

@[expose] public section

/-!
# Search in geometric domains: the core of the model class

The **names** of the model class `search-in-geometric-domains` (the split of the engine by
assumption, 13 Nov 2026, `ownscratch/assumption-split-search/inventory.md`): the value types of
the axes, their ids and levels, the families, the goal record, the axes record and the defaults of
a family, `axesToAssumptions`; the geometry of the domains in the plane; the instance, the
distribution and the strategy; what every assumption file reads (`Found`, `SameShape`,
`SameShapeUpToFaults`, `faultyRobots`); the real parameters of an instance (`searchParam`).

Every declaration here was **moved verbatim** from `MobilityMatters/Assemble/Search.lean` (the old
engine, kept as the reference), in the same namespace, so the full names are unchanged; the old
engine imports this file.  Nothing here reads the value of an axis but `axesToAssumptions` and the
ids, which only write the variant's assumptions down.
-/

namespace MobilityMatters.Assemble.Search

open MobilityMatters.Search
open MobilityMatters.Formalization
open Classical

/-- The **communication** axis: how the robots exchange information
[Czyzowicz2014Evacuating].

| value | the component of `MobilityMatters.Search` that models it |
|---|---|
| `f2f` | `Search.FaceToFace`: the robots exchange information only when they are at the same point at the same time |
| `sr` | `Search.SenderReceiver`: the senders transmit instantly at any distance, the receivers never transmit |
| `wireless` | `Search.Wireless`: every robot can send to every other robot instantly at any distance | -/
inductive Communication where
  /-- face-to-face -/
  | f2f
  /-- sender/receiver -/
  | sr
  /-- wireless -/
  | wireless
  deriving DecidableEq, Repr

/-- The **faults** axis: how unreliable the robots may be [Czyzowicz2019FaultyLine]
[Czyzowicz2021Byzantine].

| value | the component of `MobilityMatters.Search` that models it |
|---|---|
| `byzantine` | `Search.ByzantineFaults`: up to `f` robots may lie or stay silent |
| `crash` | `Search.CrashFaults`: up to `f` robots may fail to detect or to report the target |
| `none` | `Search.NoFaults`: every robot detects and reports the target | -/
inductive Faults where
  /-- Byzantine faults -/
  | byzantine
  /-- crash faults -/
  | crash
  /-- no faults -/
  | none
  deriving DecidableEq, Repr

/-- The **speeds** axis: the maximum speeds of the robots [Czyzowicz2011Patrolling]
[Bampas2019Speeds].

| value | the component of `MobilityMatters.Search` that models it |
|---|---|
| `distinct` | `Search.DistinctSpeeds`: robot `i` has its own maximum speed `v i`, known to all |
| `equal` | `Search.EqualSpeeds`: all the robots move at most at unit speed | -/
inductive Speeds where
  /-- distinct speeds -/
  | distinct
  /-- equal speeds -/
  | equal
  deriving DecidableEq, Repr

/-- The **algorithm** axis: the randomness of the strategy [Kao1996Randomized].

| value | the component of `MobilityMatters.Search` that models it |
|---|---|
| `deterministic` | `Search.DeterministicStrategy`: the trajectory is a function of the information received |
| `randomized` | `Search.RandomizedStrategy`: the trajectory may depend on random choices | -/
inductive Randomness where
  /-- deterministic -/
  | deterministic
  /-- randomized -/
  | randomized
  deriving DecidableEq, Repr

/-- The **domain** axis: the geometric domain the robots move in
[Czyzowicz2014Evacuating] [BaezaYates1993Searching] [Czyzowicz2011Patrolling].

| value | the component of `MobilityMatters.Search` that models it |
|---|---|
| `any` | `Search.AnyDomainExit`: an unspecified bounded convex domain |
| `disk` | `Search.DiskExit`: the unit disk, the robots start at its centre |
| `triangle` | `Search.TriangleExit`: the unit equilateral triangle |
| `square` | `Search.SquareExit`: the unit square |
| `line` | `Search.LineExit`: the infinite line, the exit at distance at least `1` |
| `rays` | `Search.RaysExit`: `m` rays from a junction |
| `graph` | `Search.EdgePoint`: the edges of a graph |
| `segment` | `Search.Segment`: the open fence `[0, ℓ]` |
| `circle` | `Search.Circle`: the closed fence of circumference `ℓ` |
| `triangleBoundary` | `Search.TriangleBoundaryExit`: a triangle, the robots start at a point of its boundary |
| `squareBoundary` | `Search.SquareBoundaryExit`: the unit square, the robots start at a point of its boundary |

The levels are those of the model file, where the weakest domain is `any`; the
linear-search family takes `rays` and the patrolling family `graph` for their
weakest domain. -/
inductive SearchDomain where
  /-- an unspecified bounded domain -/
  | any
  /-- the unit disk -/
  | disk
  /-- the unit equilateral triangle -/
  | triangle
  /-- the unit square -/
  | square
  /-- the infinite line -/
  | line
  /-- `m` rays from a junction -/
  | rays
  /-- the edges of a graph -/
  | graph
  /-- the open fence -/
  | segment
  /-- the closed fence -/
  | circle
  /-- a triangle, start on the boundary -/
  | triangleBoundary
  /-- the unit square, start on the boundary -/
  | squareBoundary
  deriving DecidableEq, Repr

/-- The **exits** axis: how many exits the domain has [Pattanayak2018TwoExits].

| value | the component of `MobilityMatters.Problems` that models it |
|---|---|
| `any` | `Problems.SomeExits`: `k ≥ 1` exits |
| `one` | `Problems.OneExit`: one exit |
| `two` | `Problems.TwoExits`: two exits |

The level of the axis is the one of the family `chauffeuring`, so the weakest value
of the family `evacuation` (`one`) is at level `1` here; the *default* of a family
-- the value its variants leave out -- is in `FamilyDefaults`. -/
inductive Exits where
  /-- `k ≥ 1` exits -/
  | any
  /-- one exit -/
  | one
  /-- two exits -/
  | two
  deriving DecidableEq, Repr

/-- The **goal** axis: what the family asks the robots to achieve.

The family `evacuation` has the values `all` (every robot reaches an exit),
`queen` (only the queen, [Czyzowicz2018Priority]) and `fetch` (a robot carries the
treasure to an exit, [Georgiou2019SearchFetch]) and `weighted` (two robots of
different weights, [Georgiou2023WeightedLine]; the measure is `Search.weightedTime`); the family `linear-search` has
`evacuation` (the last robot reaches the target) and `search` (the first robot
reaches the target).  The measures are `Problems.evacTime`, `Problems.queenTime`,
`Problems.fetchTime` and `Problems.searchTime`.

The level of a goal is the one of the family `evacuation`, so the weakest goal of
the family `linear-search` (`evacuation`) is at level `1` here; the *default* of a
family -- the value its variants leave out -- is in `FamilyDefaults`. -/
inductive SearchGoalKind where
  /-- every robot reaches an exit -/
  | all
  /-- the queen reaches an exit -/
  | queen
  /-- a robot carries the treasure to an exit -/
  | fetch
  /-- the first robot reaches the target -/
  | search
  /-- the last robot reaches the target -/
  | evacuation
  /-- two robots, a light and a heavy one: the weighted average of their arrival times -/
  | weighted
  deriving DecidableEq, Repr

/-- The **robots** axis: the size of the team [Czyzowicz2014Evacuating].

| value | the component of `MobilityMatters.Problems` that models it |
|---|---|
| `any` | `Problems.RobotsAny`: any `k ≥ 1` robots |
| `one` | `Problems.RobotsOne`: one robot |
| `two` | `Problems.RobotsTwo`: two robots |
| `three` | `Problems.RobotsThree`: three robots | -/
inductive Robots where
  /-- any number of robots -/
  | any
  /-- one robot -/
  | one
  /-- two robots -/
  | two
  /-- three robots -/
  | three
  deriving DecidableEq, Repr

/-- The **movement** axis of the family `patrolling`: the direction in which the robots
move along the fence [Dumitrescu2014Fence] [Kawamura2020Simple].

| value | the component of `MobilityMatters.Search` that models it |
|---|---|
| `oneWay` | `Search.OneWayMovement`: on a closed fence every robot moves only counterclockwise (its angle never decreases; it may stop) |
| `twoWay` | `Search.TwoWayMovement`: a robot moves along the fence in either direction and may reverse at any time |

The axis constrains the robots on the closed fence (`domain = circle`) only; the
assembler reads it nowhere else, so every other family leaves it at its default. -/
inductive Movement where
  /-- one-way: every robot moves counterclockwise -/
  | oneWay
  /-- two-way: a robot may reverse -/
  | twoWay
  deriving DecidableEq, Repr

/-- The **emergence of the target** (family `linear-search`, the survey's version of
18 Nov 2026): the target may become detectable only from an unknown time `τ` on
([Georgiou2026Emerging]), or it is detectable from the start.

| value | the component that models it |
|---|---|
| `emerges` | **not assembled**: the engine has no emergence time, so the generator gives the variants with this value no model |
| `present` | the semantics of every model of the engine: a robot finds the target at its first visit, from time `0` on |

The engine reads the value nowhere: `present` is the only semantics it has, and the
field only lets the assumptions of a variant record it (`axesToAssumptions`). -/
inductive Emergence where
  /-- the target is detectable from time `0` on -/
  | present
  deriving DecidableEq, Repr

instance : AtlasAxis Communication where
  level := fun c => match c with | .f2f => 0 | .sr => 1 | .wireless => 2
  none := .f2f
  level_eq_zero_iff := by intro c; cases c <;> decide

instance : AtlasAxis Faults where
  level := fun f => match f with | .byzantine => 0 | .crash => 1 | .none => 2
  none := .byzantine
  level_eq_zero_iff := by intro f; cases f <;> decide

instance : AtlasAxis Speeds where
  level := fun s => match s with | .distinct => 0 | .equal => 1
  none := .distinct
  level_eq_zero_iff := by intro s; cases s <;> decide

instance : AtlasAxis Randomness where
  level := fun r => match r with | .deterministic => 0 | .randomized => 1
  none := .deterministic
  level_eq_zero_iff := by intro r; cases r <;> decide

instance : AtlasAxis SearchDomain where
  level := fun d => match d with | .any => 0 | _ => 1
  none := .any
  level_eq_zero_iff := by intro d; cases d <;> decide

instance : AtlasAxis Exits where
  level := fun e => match e with | .any => 0 | _ => 1
  none := .any
  level_eq_zero_iff := by intro e; cases e <;> decide

instance : AtlasAxis SearchGoalKind where
  level := fun g => match g with | .all => 0 | _ => 1
  none := .all
  level_eq_zero_iff := by intro g; cases g <;> decide

instance : AtlasAxis Movement where
  level := fun m => match m with | .oneWay => 0 | .twoWay => 1
  none := .oneWay
  level_eq_zero_iff := by intro m; cases m <;> decide

instance : AtlasAxis Robots where
  level := fun r => match r with | .any => 0 | _ => 1
  none := .any
  level_eq_zero_iff := by intro r; cases r <;> decide

/-- The id the survey records for a communication model. -/
def Communication.id : Communication → String
  | .f2f => "f2f" | .sr => "sr" | .wireless => "wireless"

/-- The id the survey records for a fault model. -/
def Faults.id : Faults → String
  | .byzantine => "byzantine" | .crash => "crash" | .none => "none"

/-- The id the survey records for a speed model. -/
def Speeds.id : Speeds → String
  | .distinct => "distinct" | .equal => "equal"

/-- The id the survey records for the randomness of the algorithm. -/
def Randomness.id : Randomness → String
  | .deterministic => "deterministic" | .randomized => "randomized"

/-- The id the survey records for a domain. -/
def SearchDomain.id : SearchDomain → String
  | .any => "any" | .disk => "disk" | .triangle => "triangle" | .square => "square"
  | .line => "line" | .rays => "rays" | .graph => "graph" | .segment => "segment"
  | .circle => "circle" | .triangleBoundary => "triangle-boundary"
  | .squareBoundary => "square-boundary"

/-- The id the survey records for the number of exits. -/
def Exits.id : Exits → String
  | .any => "any" | .one => "one" | .two => "two"

/-- The id the survey records for a goal. -/
def SearchGoalKind.id : SearchGoalKind → String
  | .all => "all" | .queen => "queen" | .fetch => "fetch" | .search => "search"
  | .evacuation => "evacuation" | .weighted => "weighted"

/-- The id the survey records for the direction of movement. -/
def Movement.id : Movement → String
  | .oneWay => "one-way" | .twoWay => "two-way"

/-- The id the survey records for the emergence of the target. -/
def Emergence.id : Emergence → String
  | .present => "present"

/-- The id the survey records for the size of the team. -/
def Robots.id : Robots → String
  | .any => "any" | .one => "one" | .two => "two" | .three => "three"

/-- The **families** of the model "search in geometric domains": the survey's
problems `evacuation`, `linear-search`, `patrolling` and `chauffeuring`. -/
inductive SearchFamily where
  /-- every robot has to reach an exit [Czyzowicz2014Evacuating] -/
  | evacuation
  /-- a robot has to reach the target [BaezaYates1993Searching] -/
  | linearSearch
  /-- the robots have to patrol a fence [Czyzowicz2011Patrolling] -/
  | patrolling
  /-- a robot has to carry a crashed robot to an exit [Pattanayak2019Chauffeuring] -/
  | chauffeuring
  deriving DecidableEq, Repr

/-- The **measure** a family of the model is scored by.

| measure | the family | the component of the repository |
|---|---|---|
| `competitiveRatio` | linear search, chauffeuring | `Search.competitiveRatio`: the time divided by the distance to the target |
| `evacuationTime` | evacuation | `Problems.evacTime`: the time until the last robot reaches the exit |
| `idleTime` | patrolling | `Search.Idle`: the longest time a point of the fence is unvisited | -/
inductive SearchMeasure where
  /-- the competitive ratio -/
  | competitiveRatio
  /-- the evacuation time -/
  | evacuationTime
  /-- the idle time -/
  | idleTime
  deriving DecidableEq, Repr

/-- The **goal of a family**, with the measure the family is scored by.  The goal of
the family is the value of the `goal` axis of the variant; the measure is what the
survey's bounds are written in terms of. -/
structure SearchGoal where
  /-- the family -/
  family : SearchFamily
  /-- the measure -/
  measure : SearchMeasure

/-- The **axes** of a variant of the families of the model "search in geometric
domains": one field per axis.  The value of each field is one of the inductive types
above, and names the component of `MobilityMatters.Search` (or of
`MobilityMatters.Problems`) that models it.

The **fault budget** `f` -- the number of robots that may misbehave -- is a field of
the axes and not of the instance: the model of a variant fixes it, and the theorems of
the library are for every `f`.  A **fault-free** variant has budget `0`, so that the
environment of such a variant is never empty (an empty environment would make every
claim of the variant vacuously true); the field `faultsConsistent` says so. -/
structure SearchAxes where
  /-- the communication model -/
  communication : Communication
  /-- the fault model -/
  faults : Faults
  /-- the speed model -/
  speeds : Speeds
  /-- the randomness of the algorithm -/
  randomness : Randomness
  /-- the domain -/
  domain : SearchDomain
  /-- the number of exits -/
  exits : Exits
  /-- the goal -/
  goal : SearchGoalKind
  /-- the size of the team -/
  robots : Robots
  /-- the **fault budget** `f`: the number of robots that may misbehave -/
  faultsBudget : ℕ
  /-- the budget is **consistent with the faults axis**: a fault-free variant has
      budget `0`, so that no instance of it asks for a fault -/
  faultsConsistent : faults = .none → faultsBudget = 0
  /-- the direction of movement on the fence (the family `patrolling`); it constrains the
      robots on a closed fence only (`withMovement`) -/
  movement : Movement := .oneWay
  /-- the emergence of the target (recorded by `linear-search` only); only `present`, the
      engine's semantics, is assembled, and it is the default of every family -/
  emergence : Emergence := .present
  /-- the axes the survey **records for the variant although the value is the default of
      its family** (for instance `communication = f2f` in a variant that is about the
      face-to-face robots): they are written down in the assumptions whatever their
      value is; the other axes are written down only when they depart from the default -/
  written : List String := []

/-- The value an axis takes in a family when the family's variants do not say
otherwise.  The survey writes down an axis in the assumptions of a variant only when
the variant departs from it. -/
structure FamilyDefaults where
  /-- the default communication model -/
  communication : Communication
  /-- the default fault model -/
  faults : Faults
  /-- the default speed model -/
  speeds : Speeds
  /-- the default randomness -/
  randomness : Randomness
  /-- the default domain -/
  domain : SearchDomain
  /-- the default number of exits -/
  exits : Exits
  /-- the default goal -/
  goal : SearchGoalKind
  /-- the default size of the team -/
  robots : Robots
  /-- the default direction of movement -/
  movement : Movement

/-- The defaults of the family `evacuation`: face-to-face communication, Byzantine
faults, distinct speeds, a deterministic algorithm, an unspecified domain, one
exit, the goal "every robot reaches an exit", and any number of robots. -/
def evacuationDefaults : FamilyDefaults where
  communication := .f2f
  faults := .byzantine
  speeds := .distinct
  randomness := .deterministic
  domain := .any
  exits := .one
  goal := .all
  robots := .any
  movement := .oneWay

/-- The defaults of the family `linear-search`: as for `evacuation`, but the domain
is the star of rays and the goal is that the last robot reaches the target. -/
def linearSearchDefaults : FamilyDefaults where
  communication := .f2f
  faults := .byzantine
  speeds := .distinct
  randomness := .deterministic
  domain := .rays
  exits := .one
  goal := .evacuation
  robots := .any
  movement := .oneWay

/-- The defaults of the family `patrolling`: as for `evacuation`, but the domain is
the edges of a graph. -/
def patrollingDefaults : FamilyDefaults where
  communication := .f2f
  faults := .byzantine
  speeds := .distinct
  randomness := .deterministic
  domain := .graph
  exits := .one
  goal := .all
  robots := .any
  movement := .oneWay

/-- The defaults of the family `chauffeuring`: as for `evacuation`, but the number
of exits is unspecified.  The speeds of the chauffeuring variants are always
recorded -- the family is about robots of *different* speeds -- so the default here
is `equal`, and `distinct` is written down. -/
def chauffeuringDefaults : FamilyDefaults where
  communication := .f2f
  faults := .byzantine
  speeds := .equal
  randomness := .deterministic
  domain := .any
  exits := .any
  goal := .all
  robots := .any
  movement := .oneWay

/-- The defaults of a family of the model "search in geometric domains". -/
def SearchFamily.defaults : SearchFamily → FamilyDefaults
  | .evacuation => evacuationDefaults
  | .linearSearch => linearSearchDefaults
  | .patrolling => patrollingDefaults
  | .chauffeuring => chauffeuringDefaults

/-- The assumption of an axis, when the variant departs from the family's default. -/
def assumptionOf (name value default : String) : Assumptions :=
  if value = default then [] else [(name, value)]

/-- The assumption of an axis, when the variant departs from the family's default **or
the survey records the axis for the variant** (`written`). -/
def assumptionOfW (written : List String) (name value default : String) : Assumptions :=
  if value = default ∧ name ∉ written then [] else [(name, value)]

/-- The **assumptions** of a variant: the axes of the variant that depart from the
defaults of its family, written down in the order the survey records them (the
alphabetical order of the axis names). -/
def axesToAssumptions (axes : SearchAxes) (goal : SearchGoal) : Assumptions :=
  let d := goal.family.defaults
  assumptionOfW axes.written "algorithm" axes.randomness.id d.randomness.id ++
    assumptionOfW axes.written "communication" axes.communication.id d.communication.id ++
    assumptionOfW axes.written "domain" axes.domain.id d.domain.id ++
    assumptionOfW axes.written "emergence" axes.emergence.id Emergence.present.id ++
    assumptionOfW axes.written "exits" axes.exits.id d.exits.id ++
    assumptionOfW axes.written "faults" axes.faults.id d.faults.id ++
    assumptionOfW axes.written "goal" axes.goal.id d.goal.id ++
    assumptionOfW axes.written "movement" axes.movement.id d.movement.id ++
    assumptionOfW axes.written "robots" axes.robots.id d.robots.id ++
    assumptionOfW axes.written "speeds" axes.speeds.id d.speeds.id

/-- The **line** of the linear-search family, in the plane: the `x`-axis. -/
def lineAxis : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}

/-- The point of the line at distance `x` from the origin. -/
def linePoint (x : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, 0]

/-- The point of the star of `m` rays at distance `r` along the ray `i`, in the
plane: the ray `i` makes the angle `2π i / m` with the `x`-axis. -/
noncomputable def rayPoint (m : ℕ) (i : ℕ) (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.cos (2 * Real.pi * (i : ℝ) / m), r * Real.sin (2 * Real.pi * (i : ℝ) / m)]

/-- The **star** of `m` rays, in the plane: the union of its rays. -/
noncomputable def starPlane (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ i r, p = rayPoint m i r ∧ 0 ≤ r}

/-- The **open fence** of the patrolling family, in the plane: the segment `[0, ℓ]`
of the `x`-axis. -/
def segmentPlane (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ ℓ}

/-- The **closed fence** of the patrolling family, in the plane: the circle of
circumference `ℓ`, that is the circle of radius `ℓ / 2π`. -/
def circlePlane (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 (ℓ / (2 * Real.pi))

/-- An **instance** of a family of the model "search in geometric domains": the
hidden point (the exit, the target or the treasure), the exits of the domain, the
domain itself, the fence to be patrolled, and the robots of the team.

The instance carries the data of every family; a family's model reads the fields it
needs and the others are then unused. -/
structure SearchInstance where
  /-- the number of robots of the team -/
  k : ℕ
  /-- the speed at which the crashed robot is carried (the family `chauffeuring`) -/
  carrySpeed : ℝ
  /-- the hidden point: the exit, the target or the treasure -/
  hidden : EuclideanSpace ℝ (Fin 2)
  /-- the exits of the domain -/
  exits : Finset (EuclideanSpace ℝ (Fin 2))
  /-- the domain the robots move in -/
  domain : Set (EuclideanSpace ℝ (Fin 2))
  /-- the point the robots start from: the centre of the disk, the origin of the
      line, the junction of the star -/
  start : EuclideanSpace ℝ (Fin 2)
  /-- the fence to be patrolled (the family `patrolling`) -/
  fence : Set (EuclideanSpace ℝ (Fin 2))
  /-- the index of the queen (the goal `queen`) -/
  queen : ℕ
  /-- the index of the active robot (the family `chauffeuring`) -/
  active : ℕ
  /-- the number of rays of the star (the domain `rays`) -/
  rays : ℕ
  /-- the index of the ray the hidden point lies on (the domain `rays`) -/
  ray : ℕ
  /-- the distance of the hidden point from the junction (the domain `rays`) -/
  radius : ℝ
  /-- the length of the fence (the domains `segment` and `circle`) -/
  len : ℝ
  /-- the **indices of the robots that misbehave**: the adversary's choice.  The number
      of them is at most the budget of the variant (`axes.faultsBudget`), and it is
      empty in a fault-free variant, whose budget is `0`.  The indices are the
      positions of the robots in the team; an index that is not a robot of the team is
      ignored. -/
  faulty : Finset ℕ
  /-- the position of the crashed robot (the family `chauffeuring`) -/
  crashed : EuclideanSpace ℝ (Fin 2)
  /-- the known weight `w ≥ 1` of the heavy robot (the goal `weighted`); robot `0` is the
      light one and robot `1` the heavy one.  It is `1` in every other family. -/
  weight : ℝ := 1
  /-- the **claims of the Byzantine robots**, the adversary's choice: `lies j t = some y`
      is the false claim "the exit is at `y`" that the faulty robot `j` sends at the time
      `t` [Czyzowicz2017Faulty] [Georgiou2023OptimalCircle].  It is read only for the
      robots the adversary has made faulty, and only in the fault model `byzantine`
      (`message`); a crashed robot is silent. -/
  lies : ℕ → ℝ → Option (EuclideanSpace ℝ (Fin 2)) := fun _ _ => none
  /-- the **known distance between the exits** of an instance with two exits
      [Pattanayak2018TwoExits] ("the distance between two exits along the perimeter `d`
      is given"): every two distinct exits are at the (Euclidean) distance `sep`, the
      chord `2 sin (d/2)` of the arc `d`.  It is part of the shape (`SameShape`), so the
      strategy may depend on it; it is read only for the exits axis `two` (`ExitsOk`). -/
  sep : ℝ := 0
  /-- the **maximum speed of every robot**, known to all [Lamprou2020Fast]
      [Bampas2019Speeds]: robot `i` moves at most at the speed `speeds i`.  It is a datum
      of the instance -- its shape (`SameShape`) -- and **not** of the strategy, so that
      the algorithm does not choose how fast its robots are; the variant says which
      speed vectors it admits (`SpeedProfile`).  It is read only for the speeds axis
      `distinct` (`SpeedOk`). -/
  speeds : ℕ → ℝ := fun _ => 1

/-- A **distribution** over the random choices of the robots: a finite list of outcomes,
with their probabilities.  The probabilities are non-negative and sum to one.

A randomised algorithm is a *distribution* over strategies [Kao1996Randomized]: the
outcome is the set of coins the robots toss, and the trajectory of the strategy in that
outcome is the one the strategy gives for those coins. -/
structure SearchDistribution (k : ℕ) where
  /-- the outcomes, with their probabilities -/
  support : List ((Fin k → ℝ) × ℝ)
  /-- the probabilities are non-negative -/
  prob_nonneg : ∀ p ∈ support, 0 ≤ p.2
  /-- the probabilities sum to one -/
  prob_sum : (support.map Prod.snd).sum = 1

/-- The **point mass** on one outcome: the distribution of a deterministic strategy,
which makes one outcome and gives it all the probability. -/
def SearchDistribution.pointMass {k : ℕ} (r : Fin k → ℝ) : SearchDistribution k where
  support := [(r, 1)]
  prob_nonneg := by simp
  prob_sum := by simp

/-- The **expectation** of a function of the random choices, over a distribution: the
weighted sum of the values of the function at the outcomes of the distribution. -/
def SearchDistribution.expect {k : ℕ} (d : SearchDistribution k)
    (f : (Fin k → ℝ) → ℝ) : ℝ :=
  (d.support.map fun p => p.2 * f p.1).sum

/-- **The expectation of a constant is the constant**: a distribution whose
probabilities sum to one gives the constant back. -/
theorem SearchDistribution.expect_const {k : ℕ} (d : SearchDistribution k) (c : ℝ) :
    d.expect (fun _ => c) = c := by
  have h : (d.support.map fun p => p.2 * c).sum = c * (d.support.map Prod.snd).sum := by
    induction d.support with
    | nil => simp
    | cons p s ih =>
      show (p.2 * c + (s.map fun q => q.2 * c).sum) = c * (p.2 + (s.map fun q => q.2).sum)
      rw [ih]
      ring
  rw [SearchDistribution.expect, h, d.prob_sum]
  ring

/-- A **strategy** for the families of the model "search in geometric domains": the
trajectory of every robot, for every instance and every outcome of the random
choices; the bound the strategy claims; and what the robots report.

The bound `T` means what the measure of the variant means: absolute evacuation
time on a normalized disk, the competitive multiplier on an equal-speed all-robot
line evacuation, the competitive ratio for `linear-search`, and idle time for
`patrolling`. `TaskWithin` and `taskStrategy` spell out the goal-specific reading.  For a **randomised** strategy it is the
**expected** competitive ratio: the expectation, over the distribution `dist` the
strategy gives, of the time until the target is reached, divided by the distance to it.
The set of the senders belongs to the strategy [Georgiou2022Asymmetric].  The
**speeds** of the robots do **not**: they are a datum of the instance
(`SearchInstance.speeds`), known to all [Lamprou2020Fast] [Bampas2019Speeds], and the
speed condition of a variant with distinct speeds reads them there (`SpeedOk`).  The
field `speed` is kept for the strategies written before; no condition of the model reads
it except that a variant with equal speeds asks it to be `1`. -/
structure SearchStrategy where
  /-- the number of robots of the team -/
  k : ℕ
  /-- a nominal speed of every robot; **not read by the speed condition**, which reads the
      speeds of the instance (`SearchInstance.speeds`) -/
  speed : Fin k → ℝ
  /-- the robots that can transmit (the communication model `sr`) -/
  senders : Set (Fin k)
  /-- the random choices the robots make -/
  coins : Fin k → ℝ
  /-- the trajectory of every robot, for every instance and every outcome of the
      random choices -/
  γ : SearchInstance → (Fin k → ℝ) → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- the bound the strategy claims -/
  T : ℝ
  /-- Idle-time bound as a function of the known fence length, team and speeds. -/
  fenceBound : ℝ → ℕ → (ℕ → ℝ) → ℝ := fun _ _ _ => T
  /-- Competitive multiplier as a function of the known number of rays. -/
  raysBound : ℕ → ℝ := fun _ => T
  /-- Competitive ratio as a function of the **known speeds** of the robots (the instance's
      `speeds`, part of its shape): the measure of the two-speed variants on the line, whose
      ratio depends on the speed `v` of the slow robot [Bampas2019Speeds] (11 Nov 2026; before,
      one constant `T` had to serve every `v`, and a bound written in `v` could not be met). -/
  speedBound : (ℕ → ℝ) → ℝ := fun _ => T
  /-- The time as a function of the **start** (part of the instance's shape, known to the
      robots): the measure of the variants whose robots start at a point of the boundary of a
      polygon, whose time depends on that point [Czyzowicz2015Wireless] (11 Nov 2026). -/
  startBound : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ => T
  /-- The time as a function of the **domain and the start** (both part of the instance's shape,
      known to the robots): the measure of the variants whose polygon is not fixed, such as the
      non-obtuse triangles of [Georgiou2026Triangle] (hub task 389).  Two triangles of different
      perimeters can have the same start, so `startBound` cannot serve them. -/
  shapeBound : Set (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ => startBound
  /-- what every robot reports: `some x` claims that the hidden point is at `x` -/
  reports : SearchInstance → Fin k → ℝ → Option (EuclideanSpace ℝ (Fin 2))
  /-- the **distribution** the algorithm gives over the random choices: the outcomes and
      their probabilities.  A deterministic algorithm makes one outcome and gives it all
      the probability; a randomised one gives the distribution the survey describes
      [Kao1996Randomized].  The default is the point mass on the zero outcome. -/
  dist : SearchDistribution k := SearchDistribution.pointMass (fun _ => 0)

/-- Robot `i` has found the hidden point of the instance `w` by the time `t`: it has
reached it, and it may tell the others. -/
def Found (alg : SearchStrategy) (w : SearchInstance) (i : Fin alg.k) (t : ℝ) : Prop :=
  ∃ s, 0 ≤ s ∧ s ≤ t ∧ alg.γ w alg.coins i s = w.hidden

/-- Two instances have the **same shape** when they agree on everything but the
hidden point: the number of robots, the number of exits, the domain, the start, the
fence, the queen and the active robot, the number of rays of the star, the length of the
fence, the faulty robots and the crashed robot.

**Not** the ray the target lies on nor its distance (`ray`, `radius`; 12 Nov 2026,
`proof/linear-search-rows.md`, "Ray lower bound (shape)"): on the star they are the target
itself (`DomainOk .rays`: `hidden = rayPoint rays ray radius`), and a strategy that read them
would walk straight to the target ([BaezaYates1993Searching]: the target is "at an unknown
distance on one of the rays").  The hidden point itself is never part of the shape, and the
exits only through their number.

The **shape** of an instance is the data of the problem that is not the hidden point.
The strategy of the survey may depend on it -- the number of rays of the star, the
length of the fence, the shape of the domain -- and the causality condition below
compares the instances of the same shape only.  (This is the reading of the
hand-written model of the family `linear-search`, whose `Causal` compares the
trajectories of two *targets*.) -/
def SameShape (w w' : SearchInstance) : Prop :=
  w.k = w'.k ∧ w.carrySpeed = w'.carrySpeed ∧ w.exits.card = w'.exits.card ∧
    w.domain = w'.domain ∧ w.start = w'.start ∧ w.fence = w'.fence ∧
    w.queen = w'.queen ∧ w.active = w'.active ∧ w.rays = w'.rays ∧ w.len = w'.len ∧
    w.faulty = w'.faulty ∧
    w.crashed = w'.crashed ∧ w.weight = w'.weight ∧ w.sep = w'.sep ∧ w.speeds = w'.speeds

/-- Two instances have the **same shape up to the faults**: they agree on everything but
the hidden point (with, on the star, its ray and distance, as `SameShape`), the adversary's
choice of the faulty robots and the claims of the Byzantine ones. -/
def SameShapeUpToFaults (w w' : SearchInstance) : Prop :=
  w.k = w'.k ∧ w.carrySpeed = w'.carrySpeed ∧ w.exits.card = w'.exits.card ∧
    w.domain = w'.domain ∧ w.start = w'.start ∧ w.fence = w'.fence ∧
    w.queen = w'.queen ∧ w.active = w'.active ∧ w.rays = w'.rays ∧ w.len = w'.len ∧
    w.crashed = w'.crashed ∧ w.weight = w'.weight ∧ w.sep = w'.sep ∧ w.speeds = w'.speeds

/-- The **robots of the team of the algorithm that the adversary has made faulty**: the
robots of the team whose index the instance carries among the faulty ones. -/
def faultyRobots {k : ℕ} (w : SearchInstance) : Finset (Fin k) :=
  Finset.univ.filter fun i => i.val ∈ w.faulty

/-- **The number of the faulty robots of the team is at most the number of the faulty
indices of the instance**. -/
theorem card_faultyRobots {k : ℕ} (w : SearchInstance) :
    (faultyRobots (k := k) w).card ≤ w.faulty.card := by
  have hsub : (faultyRobots (k := k) w).image (fun i : Fin k => i.val) ⊆ w.faulty := by
    intro i hi
    simp only [Finset.mem_image] at hi
    obtain ⟨j, hj, hjval⟩ := hi
    rw [← hjval]
    exact (Finset.mem_filter.mp hj).2
  have hcard : ((faultyRobots (k := k) w).image (fun i : Fin k => i.val)).card ≤ w.faulty.card :=
    Finset.card_le_card hsub
  have himg : ((faultyRobots (k := k) w).image (fun i : Fin k => i.val)).card
      = (faultyRobots (k := k) w).card :=
    Finset.card_image_of_injective _ (by
      intro a b hab
      exact Fin.ext hab)
  rw [← himg]
  exact hcard

/-- **The offset of the start** on the boundary of a polygon (11 Nov 2026): in the unit triangle,
the distance from the start to the nearest midpoint of an edge; otherwise (the unit square), to
the nearest corner ([Czyzowicz2015Wireless] Theorems 1, 3, 6). -/
noncomputable def startOffsetOf (w : SearchInstance) : ℝ :=
  if w.domain = unitTriangle then
    Metric.infDist w.start
      {midpoint ℝ Survey.EvacuationPolygons.triangleA Survey.EvacuationPolygons.triangleB,
        midpoint ℝ Survey.EvacuationPolygons.triangleB Survey.EvacuationPolygons.triangleC,
        midpoint ℝ Survey.EvacuationPolygons.triangleA Survey.EvacuationPolygons.triangleC}
  else Metric.infDist w.start {!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]}

/-- **The distance from the start to the perimeter-splitting point** of the triangle (hub task 389):
`0` at the best start of [Georgiou2026Triangle] Theorem 1.  It is read only for the domains of
non-obtuse triangles. -/
noncomputable def startSplitOffsetOf (w : SearchInstance) : ℝ :=
  dist w.start (splitPointOf w.domain)

/-- **The real parameters of an instance** (11 Nov 2026, G7; 12 Nov 2026): the weight `w` of
the heavy robot (the goal `weighted`), the number `m` of rays of the star, the length `ℓ` of the
fence, and the maximum speed of each robot (`speeds`), and the offset of the start on the boundary of a
polygon (`startOffsetOf`, 11 Nov 2026), which the survey's bounds are written in.
The target parameters of `RealParam` are not parameters of these families (`0`). -/
noncomputable def searchParam : RealParam → SearchInstance → ℝ
  | .weight, w => w.weight
  | .rays, w => (w.rays : ℝ)
  | .fenceLength, w => w.len
  | .speedOf i, w => w.speeds i
  | .startOffset, w => startOffsetOf w
  | .sideA, w => (triSides w.domain).1
  | .sideB, w => (triSides w.domain).2.1
  | .sideC, w => (triSides w.domain).2.2
  | .startSplitOffset, w => startSplitOffsetOf w
  | _, _ => 0

/-- The goal of the family `evacuation`: the evacuation time, the time until the
last robot reaches the exit. -/
def evacuationGoal : SearchGoal where
  family := .evacuation
  measure := .evacuationTime

/-- The goal of the family `linear-search`: the competitive ratio, the time divided
by the distance to the target. -/
def linearSearchGoal : SearchGoal where
  family := .linearSearch
  measure := .competitiveRatio

/-- **The distance between two points of the line**, in the plane: the line of the
family is the `x`-axis of the plane, and the metric of the plane agrees with the metric
of the line on it. -/
lemma dist_line (a b : ℝ) :
    dist (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) (!₂[b, 0]) = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  show √((|a - b|) ^ 2 + (|0 - 0|) ^ 2) = |a - b|
  norm_num [Real.sqrt_sq_eq_abs, abs_abs]

end MobilityMatters.Assemble.Search
