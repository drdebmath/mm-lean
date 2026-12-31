module

public import MobilityMatters.Basic
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Multiplicity
public import MobilityMatters.Common.Faults
public import MobilityMatters.Common.Frames
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Graphs.Robots
public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The robots on graphs: the core — the names of the assumptions

The **core** of the model class *robots on graphs* (13 Nov 2026, the split of the engine by
assumption, `ownscratch/assumption-split/design.md`): what every variant of the class shares and
what names its assumptions, and nothing that gives an assumption a meaning.

* the **values of the axes** the survey records (`Scheduler`, `Visibility`, `GoalKind`,
  `Topology`, …, with the id the survey gives each of them), the record `GraphRobotAxes` of a
  variant's values, its goal `GraphRobotGoal`, and `axesToAssumptions`, the list the generated
  claims compare against;
* `runExclusive`, the no-collision condition of a run, which the goals read.

The **meaning** of each value is in its own file under `Assemble/GraphRobots/Assumptions/`
(`Family/Scheduler/Async.lean`, `Model/Faults/Crash.lean`, …), the topologies are under
`Assumptions/Model/Topology/`, and a variant's model composes the files of its own assumptions.

Every declaration below was moved verbatim from `Assemble/GraphRobots/Axes.lean`, in the same
namespace, so its full name is unchanged; `Axes.lean` imports this file.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open AtlasAxis

/-- The **scheduler** axis: when the robots act
([Datta2013Local], [Ooshita2022Ring], [Flocchini2013Ring]).

| value | the component that models it |
|---|---|
| `async` | `Schedule.IsAsync`: each robot's Look, Compute and Move phases take finite but adversarially chosen time |
| `ssync` | `Schedule.IsSSync`: in each round a fair adversary chooses a non-empty subset of the robots |
| `fsync` | `Schedule.IsFSync`: in every round every robot acts |
| `sequential` | `Schedule.IsSequential`: exactly one robot acts in each round, fairly |

The `sequential` value is the one of the model *mobile robots in the plane*; the
other three are the values of the `scheduler` axis of the family
`exploration-luminous`. -/
-- atlas: exploration-luminous/scheduler/async
-- atlas: exploration-luminous/scheduler/ssync
-- atlas: exploration-luminous/scheduler/fsync
-- atlas: mobile-robots-in-the-plane/scheduler/async
-- atlas: mobile-robots-in-the-plane/scheduler/ssync
-- atlas: mobile-robots-in-the-plane/scheduler/sequential
-- atlas: mobile-robots-in-the-plane/scheduler/fsync
inductive Scheduler where
  /-- asynchronous -/
  | async
  /-- semi-synchronous -/
  | ssync
  /-- fully synchronous -/
  | fsync
  /-- sequential -/
  | sequential
  deriving DecidableEq, Repr

instance : AtlasAxis Scheduler where
  level | .async => 0 | .ssync => 1 | .fsync => 2 | .sequential => 2
  none := .async
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for a scheduler. -/
def Scheduler.id : Scheduler → String
  | .async => "async"
  | .ssync => "ssync"
  | .fsync => "fsync"
  | .sequential => "sequential"

/-- The **visibility** axis of the family `exploration-luminous`: the range `φ` of
the φ-hop view of `Graphs/Robots.lean` ([Das2016Lights], §1; [Datta2013Local]).

| value | the range |
|---|---|
| `phi-1` | `1`: the robot sees its node and its neighbours |
| `phi-2` | `2` |
| `phi-3` | `3` | -/
-- atlas: exploration-luminous/visibility/phi-1
-- atlas: exploration-luminous/visibility/phi-2
-- atlas: exploration-luminous/visibility/phi-3
inductive Visibility where
  /-- `φ = 1` -/
  | phi1
  /-- `φ = 2` -/
  | phi2
  /-- `φ = 3` -/
  | phi3
  deriving DecidableEq, Repr

instance : AtlasAxis Visibility where
  level | .phi1 => 0 | .phi2 => 1 | .phi3 => 2
  none := .phi1
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for a visibility range. -/
def Visibility.id : Visibility → String
  | .phi1 => "phi-1"
  | .phi2 => "phi-2"
  | .phi3 => "phi-3"

/-- The **goal** axis of the two exploration families: what the robots are asked
to achieve ([Ooshita2022Ring], §2.3; [Ilcinkas2019Exploration]).

| value | the family it belongs to |
|---|---|
| `terminating` | both: explore, then stop for good |
| `perpetual` | `exploration-luminous`: visit every node infinitely often |
| `exclusive-perpetual` | `oblivious-exploration`: visit every node infinitely often, never colliding |
| `both` | both: the two goals are to be met | -/
-- atlas: exploration-luminous/goal/terminating
-- atlas: exploration-luminous/goal/perpetual
-- atlas: exploration-luminous/goal/both
-- atlas: oblivious-exploration/goal/terminating
-- atlas: oblivious-exploration/goal/exclusive-perpetual
-- atlas: oblivious-exploration/goal/both
inductive GoalKind where
  /-- explore, then stop for good -/
  | terminating
  /-- visit every node infinitely often -/
  | perpetual
  /-- visit every node infinitely often, never colliding -/
  | exclusivePerpetual
  /-- both goals -/
  | both
  deriving DecidableEq, Repr

instance : AtlasAxis GoalKind where
  level | .both => 0 | .terminating => 1 | .perpetual => 1 | .exclusivePerpetual => 1
  none := .both
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for a goal. -/
def GoalKind.id : GoalKind → String
  | .terminating => "terminating"
  | .perpetual => "perpetual"
  | .exclusivePerpetual => "exclusive-perpetual"
  | .both => "both"

/-- The **topology** of the graph the robots walk on: the `network` axis of the
family `exploration-luminous` (which replaces the `topology` axis of the model
*mobile agents on graphs*, because the torus is not one of its values) and the
`topology` axis of the family `oblivious-exploration`
([Flocchini2013Ring], §1; [Devismes2012Grid]; [Darwich2023Torus]). -/
-- atlas: exploration-luminous/network/arbitrary
-- atlas: exploration-luminous/network/ring
-- atlas: exploration-luminous/network/grid
-- atlas: exploration-luminous/network/torus
-- atlas: exploration-luminous/network/triangular
-- atlas: mobile-agents-on-graphs/topology/arbitrary
-- atlas: mobile-agents-on-graphs/topology/ring
-- atlas: mobile-agents-on-graphs/topology/tree
-- atlas: mobile-agents-on-graphs/topology/grid
-- atlas: mobile-agents-on-graphs/topology/complete
-- atlas: mobile-agents-on-graphs/topology/hypercube
-- atlas: mobile-agents-on-graphs/topology/bipartite
inductive Topology where
  /-- an arbitrary connected graph -/
  | arbitrary
  /-- a ring -/
  | ring
  /-- a tree -/
  | tree
  /-- a finite grid -/
  | grid
  /-- a torus -/
  | torus
  /-- a triangular grid: the rectangle enclosed triangular grid -/
  | triangular
  /-- a complete graph -/
  | complete
  /-- a hypercube -/
  | hypercube
  /-- a bipartite graph -/
  | bipartite
  deriving DecidableEq, Repr

instance : AtlasAxis Topology where
  level | .arbitrary => 0 | .ring => 1 | .tree => 1 | .grid => 1 | .torus => 1 | .triangular => 1 | .complete => 1 | .hypercube => 1 | .bipartite => 1
  none := .arbitrary
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for a topology. -/
def Topology.id : Topology → String
  | .arbitrary => "arbitrary"
  | .ring => "ring"
  | .tree => "tree"
  | .grid => "grid"
  | .torus => "torus"
  | .triangular => "triangular"
  | .complete => "complete"
  | .hypercube => "hypercube"
  | .bipartite => "bipartite"

/-- The **randomness** of the algorithm: the `algorithm` axis of the model
*mobile agents on graphs* ([Devismes2013Probabilistic]). -/
-- atlas: mobile-agents-on-graphs/algorithm/deterministic
-- atlas: mobile-agents-on-graphs/algorithm/randomized
inductive Randomness where
  /-- deterministic -/
  | deterministic
  /-- randomized -/
  | randomized
  deriving DecidableEq, Repr

instance : AtlasAxis Randomness where
  level | .deterministic => 0 | .randomized => 1
  none := .deterministic
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the randomness of the algorithm. -/
def Randomness.id : Randomness → String
  | .deterministic => "deterministic"
  | .randomized => "randomized"

/-- The **direction** of the edges of the graph: the `direction` axis of the
model *mobile agents on graphs*. -/
-- atlas: mobile-agents-on-graphs/direction/directed
-- atlas: mobile-agents-on-graphs/direction/undirected
inductive Direction where
  /-- directed -/
  | directed
  /-- undirected -/
  | undirected
  deriving DecidableEq, Repr

instance : AtlasAxis Direction where
  level | .directed => 0 | .undirected => 1
  none := .directed
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the direction of the edges. -/
def Direction.id : Direction → String
  | .directed => "directed"
  | .undirected => "undirected"

/-- The **body** of the robots: the `body` axis of the model *mobile robots in
the plane* ([Flocchini2008Deployment], §3: the robots of the deployment family
are points). -/
-- atlas: mobile-robots-in-the-plane/body/fat
-- atlas: mobile-robots-in-the-plane/body/point
inductive Body where
  /-- fat robots: they cannot be at the same point -/
  | fat
  /-- point robots -/
  | point
  deriving DecidableEq, Repr

instance : AtlasAxis Body where
  level | .fat => 0 | .point => 1
  none := .fat
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the body of the robots. -/
def Body.id : Body → String
  | .fat => "fat"
  | .point => "point"

/-- The **visibility** of the plane: the radius at which a robot sees the
others, as the model *mobile robots in the plane* records it
([Flocchini2008Deployment], §3: the robots of the deployment family see every
other robot).

| value | the component of the plane |
|---|---|
| `unlimited` | `Plane.SeesUnlimited`: the robot sees every other robot |
| `limited` | `Plane.SeesLimited V`: the robot sees the robots within the distance `V` |

The plane's own axis value is `Plane.Visibility`, in
`MobilityMatters/Plane/LCM.lean`; the assembler repeats the two values because
it must attach an *id* to every value of every axis, and because the circle's
Look–Compute–Move system -- the one that would use them -- is still missing
from that file.  The radius of the `limited` value is a parameter of the model
and not of the axis, so the axis has no level-0 value in the atlas's sense,
exactly as `Plane.Visibility` has none. -/
-- atlas: mobile-robots-in-the-plane/visibility/limited
-- atlas: mobile-robots-in-the-plane/visibility/unlimited
inductive PlaneVisibility where
  /-- the robot sees every other robot -/
  | unlimited
  /-- the robot sees the robots within the distance `V` -/
  | limited (V : ℝ)

/-- The id the survey records for the visibility of the plane. -/
def PlaneVisibility.id : PlaneVisibility → String
  | .unlimited => "unlimited"
  | .limited _ => "limited"

/-- The **movement** of the plane: whether a move ends at the destination, or
the robot may stop on the way ([Flocchini2008Deployment], §3: the robots of the
deployment family move non-rigidly, that is, they may be stopped on the way).

| value | the component of the plane |
|---|---|
| `non-rigid` | `Plane.NonRigidMove δ`: the robot travels at least `δ` and may stop before the destination |
| `rigid` | `Plane.RigidMove`: the robot ends at its destination |

The plane's own axis value is `Plane.Movement`, in
`MobilityMatters/Plane/LCM.lean`; see `PlaneVisibility` above. -/
-- atlas: mobile-robots-in-the-plane/movement/non-rigid
-- atlas: mobile-robots-in-the-plane/movement/rigid
inductive PlaneMovement where
  /-- non-rigid moves: the robot may stop on the way -/
  | nonRigid
  /-- rigid moves: the robot ends at its destination -/
  | rigid
  deriving DecidableEq, Repr

/-- The id the survey records for the movement of the plane. -/
def PlaneMovement.id : PlaneMovement → String
  | .nonRigid => "non-rigid"
  | .rigid => "rigid"

/-- The **opacity** of the robots: the `opacity` axis of the model *mobile
robots in the plane* -- a transparent robot does not hide the robots behind it. -/
-- atlas: mobile-robots-in-the-plane/opacity/opaque
-- atlas: mobile-robots-in-the-plane/opacity/transparent
inductive Opacity where
  /-- opaque: the robots hide one another -/
  | opaque
  /-- transparent -/
  | transparent
  deriving DecidableEq, Repr

instance : AtlasAxis Opacity where
  level | .opaque => 0 | .transparent => 1
  none := .opaque
  level_eq_zero_iff a := by cases a <;> simp

/-- The id the survey records for the opacity of the robots. -/
def Opacity.id : Opacity → String
  | .opaque => "opaque"
  | .transparent => "transparent"

/-- The **start policy** of a variant: who chooses the initial configuration of
the robots, and under which constraint.

* `designated`: the **algorithm** chooses it (`GraphRobotProgram.initPos`), as in
  the myopic luminous exploration of rings, grids and tori, whose algorithms
  start from designated (or locally defined) configurations ([Ooshita2022Ring],
  [Nagahama2022Grid], [Darwich2023Torus]: "with a finite range no algorithm
  explores from every initial configuration");
* `towerFree`: the **adversary** chooses it among the configurations without
  towers (no two robots on one node), as in the exploration of rings and grids by
  oblivious robots with full visibility ([Flocchini2013Ring], [Lamani2010Ring],
  [Devismes2012Grid]: "every execution starting from a towerless configuration");
* `arbitrary`: the **adversary** chooses it, with no constraint (the deployment
  of [Flocchini2008Deployment]: the robots are initially placed arbitrarily).

The adversarial start is part of the **instance** (`GraphRobotInstance.start`, ...);
the model admits an algorithm on an instance only when the instance's start
satisfies the policy (`StartPolicy.ok`). -/
inductive StartPolicy where
  /-- the algorithm chooses the start -/
  | designated
  /-- the adversary chooses a start without towers -/
  | towerFree
  /-- the adversary chooses any start -/
  | arbitrary
  deriving DecidableEq, Repr

/-- The identifier of a start policy. -/
def StartPolicy.id : StartPolicy → String
  | .designated => "designated"
  | .towerFree => "tower-free"
  | .arbitrary => "arbitrary"

/-- The id the survey records for the memory axis (the lights): the values of
`Common.LightAccess`, with the ids of the survey
([Das2016Lights], §1; [Flocchini2016Constant], §2). -/
def memoryId : LightAccess → String
  | .none => "oblivious"
  | .own => "fsta"
  | .others => "fcom"
  | .both => "lights"

/-- The id the survey records for the faults axis: the values of `Common.Faults`
([Pelc2018Crash], §1.2; [Chand2023FaultTolerant], §2). -/
def faultsId : Faults → String
  | .strongByzantine => "strong-byzantine"
  | .weakByzantine => "weak-byzantine"
  | .crash => "crash"
  | .none => "none"

/-- The id the survey records for the multiplicity-detection axis: the values of
`Common.Multiplicity` ([Prencipe2007Impossibility], §3). -/
def multiplicityId : Multiplicity → String
  | .none => "none"
  | .weak => "weak"
  | .strong => "strong"

/-- The id the survey records for the chirality axis: the values of
`Graphs.Robots.Chirality` ([Blin2010Exclusive]; [Bramas2023Chirality]). -/
def chiralityId : Graphs.Chirality → String
  | .none => "none"
  | .common => "common"

/-- The id the survey records for the exclusivity axis: the values of
`Graphs.Robots.Exclusivity` ([Blin2010Exclusive]). -/
def exclusivityId : Graphs.Exclusivity → String
  | .towers => "towers"
  | .exclusive => "exclusive"

/-- The id the survey records for the frames axis of the plane: the values of
`Common.Frames.Agreement` ([Rauch2021Chirality]; [Darwich2023Torus], §2). -/
def framesId : Agreement → String
  | .none => "none"
  | .chirality => "chirality"
  | .oneAxis => "one-axis"
  | .compass => "compass"

/-- The id the survey records for the identifiers axis: the values of
`Graphs.Agents.Ids`. -/
def idsId : Graphs.Ids → String
  | .anonymous => "anonymous"
  | .homonymous => "homonymous"
  | .unique => "unique"

/-- The id the survey records for the dynamics axis: the values of
`Graphs.Dynamics.Dynamics`. -/
def dynamicsId : Graphs.Dynamics → String
  | .temporal => "temporal"
  | .oneInterval => "1-interval"
  | .static => "static"

/-- **Frame consistency** (12 Nov 2026): whether a robot keeps its handedness from round to
round.  With `perRound` (the default) the adversary gives every robot any frame in every round
(*self-inconsistent* robots, [Darwich2023Torus] §2).  With `perRobot` each robot keeps the
same clockwise sense in every round, the robots need not agree on it, and the rotation is still
the adversary's in every round: [Das2025Triangular] §2, "We have given an algorithm where the
robots have consistent chirality i.e. the clockwise sense remains the same in each round".  Only
the triangular grid reads it (`triEnv`); the generator refuses it on other topologies. -/
inductive FrameConsistency where
  /-- any frame in every round -/
  | perRound
  /-- each robot keeps its handedness in every round -/
  | perRobot
  deriving DecidableEq, Repr

/-- The **axes** of a variant of the three families: one field per axis.  The
value of each field is one of the inductive types above (or one of the axes
defined in the layers below), and names the component of the repository that
models it. -/
structure GraphRobotAxes where
  /-- the scheduler: when the robots act -/
  -- assembles: scheduler
  scheduler : Scheduler
  /-- the memory: the light of the robots (`Common.LightAccess`) -/
  -- assembles: memory
  memory : LightAccess
  /-- the visibility: the range of the φ-hop view -/
  -- assembles: visibility
  visibility : Visibility
  /-- the visibility of the plane: the radius at which a robot sees the others -/
  planeVisibility : PlaneVisibility
  /-- the chirality: whether the robots agree on the direction of the ring -/
  -- assembles: chirality
  chirality : Graphs.Chirality
  /-- the frames: what the robots agree about in the plane -/
  frames : Agreement
  /-- the goal: what the robots are asked to achieve -/
  -- assembles: goal
  goal : GoalKind
  /-- the topology: the graph the robots walk on -/
  -- assembles: topology
  topology : Topology
  /-- the faults: how much the robots may misbehave -/
  -- assembles: faults
  faults : Faults
  /-- the randomness of the algorithm -/
  algorithm : Randomness
  /-- the identifiers of the robots -/
  ids : Graphs.Ids
  /-- the multiplicity detection: what the view says about the robots on a node -/
  multiplicity : Multiplicity
  /-- the exclusivity: whether two robots may stand on the same node -/
  -- assembles: exclusivity
  exclusivity : Graphs.Exclusivity
  /-- the dynamics of the graph -/
  dynamics : Graphs.Dynamics
  /-- the direction of the edges -/
  direction : Direction
  /-- the body of the robots -/
  body : Body
  /-- the opacity of the robots -/
  opacity : Opacity
  /-- the movement of the robots -/
  movement : PlaneMovement
  /-- the **crash budget** `f`: the number of robots that may misbehave.  This is
  the number the `faults` axis leaves open, and it is a parameter of the
  *variant*, not of the instance: the model of a variant fixes it, and the
  theorems of the library are for every `f`.

  A **fault-free** variant has budget `0`, and a **crash-tolerant** variant has
  the smallest budget that makes it meaningful, `1`: the survey's data does not
  record the number of the robots that may crash ([Ooshita2024Crash] asks for
  the results for every `f`), so the model of such a variant takes `f = 1` and
  says so here. -/
  -- assembles: faults
  crashes : ℕ
  /-- the **start policy** of the variant (S5): whether the algorithm or the
  adversary chooses the initial configuration, and under which constraint.  The
  generator decides it per variant from the survey's data
  (`scripts/generate_models.py`, `GRAPHROBOT_START`). -/
  start : StartPolicy
  /-- The budget is **consistent with the faults axis**: a fault-free variant
  has budget `0`, so that the environment of such a variant is never empty
  (an empty environment would make every claim of the variant vacuously
  true). -/
  faultsConsistent : faults = .none → crashes = 0
  /-- the **frame consistency** of the robots (`FrameConsistency`): not an assumption the survey
  records for a variant, but a condition of a source's algorithm, set by the generator's
  reviewed table `GRAPHROBOT_FRAME_CONSISTENCY`; the default is the weakest robot -/
  frameConsistency : FrameConsistency := .perRound

/-- The **families** the assembler serves. -/
inductive GraphRobotFamily where
  /-- exploration by luminous robots: `exploration-luminous` -/
  | explorationLuminous
  /-- exploration by oblivious robots: `oblivious-exploration` -/
  | obliviousExploration
  /-- uniform deployment on a ring: `ring-deployment` -/
  | ringDeployment
  deriving DecidableEq, Repr

/-- The **measure** a family is scored by.

| measure | the family | the measures of the family |
|---|---|---|
| `robotsAndColours` | `exploration-luminous` | the number of robots `k` and the number of colours `c` |
| `robotsAndMoves` | `oblivious-exploration` | the number of robots `k` and the total number of moves |
| `timeAndColours` | `ring-deployment` | the time (rounds or epochs) and the number of colours | -/
inductive GraphRobotMeasure where
  /-- the number of robots and the number of colours -/
  | robotsAndColours
  /-- the number of robots and the total number of moves -/
  | robotsAndMoves
  /-- the time and the number of colours -/
  | timeAndColours
  deriving DecidableEq, Repr

/-- The **goal** of a family, with the measure the family is scored by: the goal
axis of the variant, and the measures of `Survey/<Family>/Goal.lean`. -/
structure GraphRobotGoal where
  /-- the family -/
  family : GraphRobotFamily
  /-- the goal axis of the variant -/
  goal : GoalKind
  /-- the measure the family is scored by -/
  measure : GraphRobotMeasure

/-- The assumption of an axis, when the variant departs from the default of the
family. -/
def assumptionOf (name value default : String) : Assumptions :=
  if value = default then ([] : Assumptions) else [(name, value)]

/-- The **assumptions** of a variant: the axes the variant fixes, written down
in the order the survey records them (the alphabetical order of the axis names).

* for the family `exploration-luminous` the axes are `chirality`, `direction`,
  `dynamics`, `faults`, `goal`, `memory`, `network`, `scheduler` and
  `visibility`; the last two are written down only when the variant departs
  from the weakest value of the axis (`phi-1` and `none`);
* for the family `oblivious-exploration` the axes are `algorithm`, `direction`,
  `dynamics`, `goal`, `scheduler` and `topology`;
* for the family `ring-deployment` the axes are `body`, `faults`, `frames`,
  `opacity` and `visibility`. -/
def axesToAssumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal) : Assumptions :=
  match goal.family with
  | .explorationLuminous =>
    assumptionOf "chirality" (chiralityId axes.chirality) (chiralityId .none) ++
      [("direction", Direction.id axes.direction),
       ("dynamics", dynamicsId axes.dynamics),
       ("faults", faultsId axes.faults),
       ("goal", GoalKind.id axes.goal),
       ("memory", memoryId axes.memory),
       ("network", Topology.id axes.topology),
       ("scheduler", Scheduler.id axes.scheduler)] ++
      assumptionOf "visibility" (Visibility.id axes.visibility) (Visibility.id .phi1)
  | .obliviousExploration =>
    [("algorithm", Randomness.id axes.algorithm),
     ("direction", Direction.id axes.direction),
     ("dynamics", dynamicsId axes.dynamics),
     ("goal", GoalKind.id axes.goal),
     ("scheduler", Scheduler.id axes.scheduler),
     ("topology", Topology.id axes.topology)]
  | .ringDeployment =>
    [("body", Body.id axes.body),
     ("faults", faultsId axes.faults),
     ("frames", framesId axes.frames),
     ("opacity", Opacity.id axes.opacity),
     ("visibility", PlaneVisibility.id axes.planeVisibility)]

/-- The **no collision** condition of a run: no two robots are ever on the same
node.  This is the exclusivity the `exclusive-perpetual` goal asks for
([Blin2010Exclusive]); the third condition of the survey -- that no two robots
cross the same edge in opposite directions -- is a property of the *moves* of the
model, not of the temporal goal, and is not stated here. -/
def runExclusive {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : RelaxedExecution sys alg) : Prop :=
  ∀ t i j, i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1

end MobilityMatters.Assemble.GraphRobots
