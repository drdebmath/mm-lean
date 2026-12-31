module

public import MobilityMatters.Assemble.GraphRobots.Axes
public import MobilityMatters.Assemble.GraphRobots.Ring
public import MobilityMatters.Assemble.GraphRobots.Circle
public import MobilityMatters.Assemble.GraphRobots.Grid
public import MobilityMatters.Assemble.GraphRobots.Torus
public import MobilityMatters.Assemble.GraphRobots.Triangular
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Precondition

@[expose] public section

/-!
# The assembler of the model "luminous robots on graphs"

Following `DESIGN.md` (layer 2), nobody writes the model of a variant by hand: this
file *assembles* it from the values of its axes.  The assembler is

```
assemble : GraphRobotAxes → GraphRobotGoal → Formalization.Model
```

* `GraphRobotAxes` has one field per axis; the value of an axis is one of the
  inductive types below, whose constructors carry the ids the survey records
  (`async`, `ssync`, `fsync`, `oblivious`, `fsta`, `fcom`, `lights`, `phi-1`,
  `phi-2`, `phi-3`, `none`, `common`, `terminating`, `perpetual`,
  `exclusive-perpetual`, `both`, `ring`, `grid`, `torus`, `none`, `crash`,
  `deterministic`, `randomized`, `anonymous`, `towers`, `exclusive`, `static`,
  `undirected`, `point`, `transparent`, `non-rigid`, `chirality`, `one-axis`,
  `compass`, `unlimited`);
* every value of an axis names a component that already exists elsewhere in the
  repository -- `Common.LightAccess` (the lights), `Common.Faults` (the faults),
  `Common.Multiplicity` (the multiplicity detection), `Graphs.Robots.Chirality`
  (the chirality of a ring), `Graphs.Robots.Exclusivity` (towers or exclusive
  robots), `Common.Frames.Agreement` (the frames of the plane),
  `Graphs.Agents.Ids` (the identifiers), `Graphs.Dynamics.Dynamics` (the
  dynamics of the graph) -- and the assembler *uses* those components; nothing
  is redefined here;
* `GraphRobotGoal` packages the goal of the family with the measure the family
  is scored by, as `Survey/<Family>/Goal.lean` states them.

The families served are the three that put **robots** on a **ring**, a **grid**
or a **circle**: `exploration-luminous` and `oblivious-exploration` (both of the
model *mobile agents on graphs*) and `ring-deployment` (of the model *mobile
robots in the plane*, whose ring is the circle `AddCircle L`).

## The shape of the model: the team and the crash budget

Two things are **measures of the algorithm** and **parameters of the variant**,
and not parts of the instance.  This is the shape the survey's claims have, and
getting it wrong would refute every claim of the survey for the shape of the
model alone.

* **The team of robots is a measure of the algorithm.**  The number of robots
  that walk on the ring is the field `robots` of the program, and it is the
  measure `agents` of the model (`Model.agents`).  The instance is the ring
  -- its number of nodes -- with the adversary's placement for a team of every
  size; whether the execution starts from it or from the program's placement
  (`GraphRobotProgram.initPos`) is the variant's **start policy** (S5,
  `StartPolicy`).  The framework's `team`, which is a function of the
  instance, is therefore `0`, and the theorems
  `assemble_has_an_instance_at_every_admissible_size` and
  `explorationLuminous_admits_three_robots_two_colours` say that the model has
  an instance for every algorithm at every admissible size, and that it admits
  an algorithm with the team and the colours of the result of [Ooshita2022Ring].
* **The crash budget is a parameter of the variant.**  The number `f` of the
  robots that may crash is the field `crashes` of the axes, and the environment
  (`graphEnv`) and the goal (`graphGoal`) read it from there.  A fault-free
  variant has budget `0` -- the field `faultsConsistent` of the axes says so,
  so that the environment of a fault-free variant is never empty -- and a
  crash-tolerant variant has the smallest budget that makes it meaningful, `1`:
  the survey's data does not record the number, and the theorems of the library
  are for every `f`.

## The assumptions of a variant

`axesToAssumptions` writes down the assumptions of a variant in the order and
with the omissions the survey uses: an axis is written down when the variant
fixes it, and the family decides which axes those are.  For the family
`exploration-luminous` the axes `visibility` and `chirality` are written down
only when the variant departs from the family's weakest value (`phi-1` and
`none` respectively); for `oblivious-exploration` and `ring-deployment` the
survey records a fixed list of axes, which is written down in full.

## What is proved here

* the assumptions of the assembled model are the assumptions of the variant
  (`assemble_assumptions`);
* the assumptions of three example variants -- `exploration-luminous`'s
  `ring-fsync-perpetual`, `oblivious-exploration`'s `ring` and
  `ring-deployment`'s `oriented` -- are the ones the survey records
  (`axesToAssumptions_ring_fsync_perpetual`,
  `axesToAssumptions_oblivious_ring`, `axesToAssumptions_ring_deployment_oriented`);
* the **model is not vacuous**: an algorithm and an instance exist
  (`assemble_nonempty`), and for the two exploration families the goal is false
  of the algorithm that does nothing (`assemble_goal_fails_for_the_idle_algorithm`);
* the **asynchronous semantics** of the `async` value of the scheduler axis:
  the executions of an asynchronous variant are the **asynchronous** ones -- the
  events, with the fairness -- and the *frozen* execution, the one in which
  nobody is ever activated, is **not** among them: an asynchronous execution in
  which every robot acts exists (`graphAsync_execution_exists`), and the frozen
  execution is not admitted (`graphAsync_frozen_not_admitted`,
  `Scheduler.frozen_not_admitted`);
* the **start of the family `ring-deployment` is the adversary's**: the
  deployment of the survey is from an arbitrary configuration, so the start is
  part of the instance (`CircleInstance.start`) and not of the program; the
  instances of the model do not all share a start
  (`circle_instances_do_not_share_a_start`), so a claim of the survey cannot be
  discharged by one particular placement;
* the **shape of the model does not refute the survey's claims**:
  - instances exist for the team of every algorithm, at every admissible size
    (`assemble_has_an_instance_at_every_admissible_size`);
  - the team of an instance is `0` and the measure `agents` is the team of the
    algorithm (`assemble_team_of_an_instance_is_zero`,
    `graphModel_team_is_zero`, `circleModel_team_is_zero`,
    `graphModel_agents_is_the_team`, `circleModel_agents_is_the_team`);
  - the model of the family `exploration-luminous` admits an algorithm with
    three robots and two colours -- the team and the colours of the result of
    [Ooshita2022Ring] -- so that the shape of the model cannot refute it
    (`explorationLuminous_admits_three_robots_two_colours`), and the models of
    the two other families admit an algorithm with *any* team
    (`obliviousExploration_admits_any_team`, `ringDeployment_admits_any_team`);
  - the crash budget is read from the axes and not from the instance
    (`graphEnv_reads_the_budget_from_the_axes`), and a fault-free variant has
    budget `0` (`GraphRobotAxes.faultFree_has_no_budget`);
* the **inclusions between the values of the axes**: a fully synchronous
  execution is a semi-synchronous one (`fsync_isSSync_exec`), a robot that
  sees further sees everything a nearer-sighted robot sees
  (`visibility_determines`), and the robots with a common chirality are among
  those without one (`chirality_common_le_none`).

## The axes that are not assembled yet

Every axis below is *recorded* -- it has a field, an id and a place in the
assumptions list -- but some of its values are not yet turned into a
restriction of the model.  Each such case says why.

* **the scheduler `async`**: the engine of `Common/Round.lean` is *round based*,
  and the semantics of the asynchronous model is the one of the shared bridge
  (`MobilityMatters/Common/Async.lean`): the executions of an asynchronous
  variant are the **asynchronous** ones -- the events, with the fairness -- and
  the *frozen* execution, in which nobody is ever activated, is **not** among
  them (`Scheduler.frozen_not_admitted`).  The bridge from an asynchronous
  schedule to the *epochs* the survey's time measure counts is still missing
  (the goal files of the families say so: `Survey/RingDeployment/Goal.lean`,
  "the **bridge from an asynchronous schedule to a run** ... PENDING"), so the
  time measure of the model is still `0`.
* **the memory `fsta` and `fcom`**: the φ-hop view of `Graphs/Robots.lean` reads
  the colours of *every* robot in range, its own included.  A view that reads
  only its own light (FSTA) or only the lights of the others (FCOM) needs
  another view type, which does not exist yet.  The two values the variants use
  (`oblivious` and `lights`) *are* assembled.
* **the algorithm `randomized`**: the Look–Compute–Move engine is deterministic,
  and the randomized variant of `oblivious-exploration` (which must stop
  correctly with probability 1, [Devismes2013Probabilistic]) needs a
  probability layer, which the repository does not have.
* **the faults `strong-byzantine` and `weak-byzantine`**: the robots of these
  families are **anonymous**, so they have no identifier to forge; the
  Byzantine condition is therefore the one of `Common/Faults.lean` (arbitrary
  behaviour of at most `f` robots), which is what the model uses.
* **the topology**: the **topology is a restriction of the assembled model**.
  `Graphs/Robots.lean` gives the **ring** its distance (`ringDist`) and its
  frames (`ringRotation`, `ringFlip`), the **grid** its distance
  (`gridDist`, the Manhattan distance) and its frames -- the eight symmetries
  of the square, `gridRotations` being the rotations of the grid -- and the
  **torus** its distance (`torusDist`, the sum of the two ring distances) and
  its frames -- the translations and the reflections of the torus,
  `torusTranslations` being the translations.  The model assembled here is
  therefore the model of a **ring**, of a **grid** or of a **torus**, according
  to the value of the `topology` axis: `buildModel` reads it, and the instances
  of the model are the instances of that topology (`GraphRobotInstance`,
  `GridRobotInstance`, `TorusRobotInstance`, `TriRobotInstance`).  The other values of
  the axis (`arbitrary`, `tree`, `complete`, `hypercube`, `bipartite`) are **not**
  assembled yet: their model is the model of the ring.
* **the dynamics, the direction, the multiplicity, the identifiers, the body,
  the opacity and the movement**: the assembled model is a *static*,
  *undirected* ring of *anonymous*, *point*, *transparent* robots with *strong*
  multiplicity detection, and the values that depart from these are recorded but
  not yet turned into a restriction.  The `multiplicity` value `none` of the
  plane model (the default of the family `ring-deployment`) is in particular
  *not* the model of the circle below, whose view tells a robot how many robots
  stand at each point.
* **the visibility of the plane (`limited`) and the frames of the plane**: the
  circle below is *oriented* -- the robots agree on the clockwise direction,
  which is what the `frames = chirality` value of the family means
  ([Flocchini2008Deployment], §3) -- and every robot sees every other one.  The
  radius of the `limited` value of the plane's visibility axis is not assembled:
  the distance between two points of the circle is not decidable in a computable
  way, and the standard variant of the family uses `unlimited` anyway.
* **the model of the family `ring-deployment`**: it is assembled (with the
  survey's own goal, read on the positions of an execution), but the failure of
  its goal for the algorithm that does nothing is not proved here: the step of
  the circle's system is the addition on the circle, and the computation of that
  addition is not settled in this file.

[Devismes2013Probabilistic]: https://inria.hal.science/inria-00360305

Since 12 Nov 2026 the parts of the engine are separate files under `Assemble/GraphRobots/`
(`Axes`, `Ring`, `Circle`, `Grid`, `Torus`, `Triangular`), this file is the assembler
(`restrictModel`, `buildModel`, `assemble`), and the example variants and the sanity theorems
are `Assemble/GraphRobots/Sanity.lean`; every declaration kept its full name.

Since 13 Nov 2026 the engine is also **split by assumption** (`ownscratch/assumption-split/design.md`):
the names of the assumptions are in `Assemble/GraphRobots/Core.lean`, the meaning of each value of
each axis is in its own file under `Assemble/GraphRobots/Assumptions/`, and the variants listed in
the generator's `GRAPHROBOT_SPLIT_VARIANTS` compose their model from the files of their own
assumptions (`Assumptions/Model/Topology/<T>.lean`, `assemble axes goal parts`), without importing
this file.  This assembler stays as the **reference**: `Assemble/GraphRobots/SplitCheck.lean` proves
that every value file means what this engine means at that value and that each topology's composed
assembler is this one, and the generated `SplitCheckVariants.lean` that every converted model is
`assemble axes_<v> goal_<v>`.  Since stage 2 (13 Nov 2026, `ownscratch/assumption-split-2/`)
the proofs of the converted variants are stated over the composed models (the topology's `task`,
`env` and the variant's `parts_<v>`) and do not import this file.  Since stage 3 (13 Nov 2026,
`ownscratch/assumption-split-3/`) the grid variants of the two exploration families are composed
too (`Topology/GridEgo.lean`, the egocentric grid of `exploration-luminous`;
`Topology/GridWholeView.lean`, the grid with the papers' whole view of `oblivious-exploration`), the
variants on the papers' own models (`Assemble/Luminous*.lean`) import only `Core`, and
`Survey/ExplorationLuminous/Proofs.lean` is split per variant.  This file is now imported only by
the reference files (`SplitCheck*.lean`, `Assemble/GridEgo.lean`, `Assemble/ObliviousGridFull.lean`),
its own sanity checks (`Sanity.lean`, the families' `AssumptionChecks.lean`,
`Survey/ExplorationLuminous/Proofs/Engine.lean`) and the family `ring-deployment`
(`Assemble/RingDeploymentTeam.lean`, the circle; not converted).
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open AtlasAxis

/-! ## The assembler -/

-- `restrictModel` and `restrictModel_assumptions` are in
-- `GraphRobots/Assumptions/Model/Precondition.lean` (moved verbatim on 13 Nov 2026).

/-- The **model of a variant**, built from the axes and the goal of the
family.  The rings of the family `oblivious-exploration` are assembled with the papers'
view (`obliviousRingModel`, S10). -/
def buildModel (axes : GraphRobotAxes) (goal : GraphRobotGoal) : GraphRobotModel :=
  match goal.family with
  | .explorationLuminous =>
    match axes.topology with
    | .grid => gridModel axes goal.family goal.goal
    | .torus => torusModel axes goal.family goal.goal
    | .triangular => triModel axes goal.family goal.goal
    | _ => graphModel axes goal.family goal.goal
  | .obliviousExploration =>
    match axes.topology with
    | .grid => gridModel axes goal.family goal.goal
    | .torus => torusModel axes goal.family goal.goal
    | .triangular => triModel axes goal.family goal.goal
    | _ => obliviousRingModel axes goal.goal
  | .ringDeployment => circleModel axes

/-- The **assembled model** of a variant: the assumptions of the variant, the
instances of the family, the admissible programs, the goal of the family and
the measures it is scored by.

The model is built from the components of the layers: the Look–Compute–Move
engine and the schedulers of `Common/Round.lean` and `Common/Schedule.lean`, the
lights of `Common/Memory.lean`, the multiplicity detection of
`Common/Multiplicity.lean`, the frames of `Common/Frames.lean`, the faults of
`Common/Faults.lean`, the robots on graphs of `Graphs/Robots.lean`, and the
goals of `Survey/<Family>/Goal.lean`. -/
noncomputable def assemble (axes : GraphRobotAxes) (goal : GraphRobotGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := (buildModel axes goal).World
  Algo := (buildModel axes goal).Algo
  goal := (buildModel axes goal).goal
  Solves := (buildModel axes goal).Solves
  team := (buildModel axes goal).team
  size := (buildModel axes goal).size
  edges := (buildModel axes goal).edges
  degree := (buildModel axes goal).degree
  agents := (buildModel axes goal).agents
  colours := (buildModel axes goal).colours
  bits := (buildModel axes goal).bits
  time := (buildModel axes goal).time
  admits := (buildModel axes goal).admits

/-- The **assembled model carries the assumptions of the variant**. -/
theorem assemble_assumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal) :
    (assemble axes goal).assumptions = axesToAssumptions axes goal := rfl

end MobilityMatters.Assemble.GraphRobots
