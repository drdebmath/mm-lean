module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Problems.Exploration

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/ObliviousExploration/Models.lean`.
-/

/-!
# Exploration by oblivious robots: the goal of the family, its measures and its defaults

The survey's family `oblivious-exploration`
(`data/problems/oblivious-exploration.json`, model `mobile-agents-on-graphs`) is
**exploration by oblivious Look–Compute–Move robots**.  `k` **anonymous**,
**oblivious** robots run **Look–Compute–Move cycles** on an anonymous graph with `n`
**nodes**: in a **Look** a robot takes a **snapshot** that shows, for every node, whether
it holds no robot, one robot, or several (a **tower**); in a **Compute** it decides, from
that snapshot alone, whether to stay or to move to a **neighbour**; in a **Move** it does
so.  The robots keep **nothing** from one cycle to the next, they start on distinct
nodes, they have no **common chirality** (they cannot tell the two directions of a ring
apart), and the **adversary** -- the **scheduler** -- decides which robots are activated
and when.  The configuration of the robots -- their positions -- is therefore the only
place where the progress of the exploration can be recorded
([Flocchini2013Ring], §1; [Lamani2010Ring]).

The family has **five variants** and **two goals**, and this file states the goals
**once**, for the whole family, on top of the two layers that every model of the survey
shares:

* `MobilityMatters.Common.Goals` gives the temporal vocabulary: `Exploration`,
  `InfinitelyOften`, `ExclusivePerpetualExploration` and `BothGoals`;
* `MobilityMatters.Common.Round` gives the **Look–Compute–Move engine**: a `System`
  (the positions, the **light** -- the **colours** -- the **views**, the actions and the
  adversary's per-round choices), an `Algorithm` (the program every robot runs, with its
  internal state), a `Configuration` and an `Execution`.

The survey's own **specification** of the family is `Problems.ExplorePerpetual` (tagged
`-- problem: oblivious-exploration` in `MobilityMatters/Problems/Exploration.lean`):
"every node is visited at least once; no halting required", with the strong sibling
`Problems.ExploreInfinitelyOften` ("every node is visited infinitely often").  This file
does not restate them -- it *reads* them, on the **walk** of a robot and on the team of
the robots, which is the point: the specification says what must happen to the robots,
the engine says how the robots are run.

## The goals, one definition per value of the goal axis

| value of the goal axis | the goal | the Lean definition | the specification it reads |
| --- | --- | --- | --- |
| `terminating` | explore, then stop for good | `TerminatingGoal` | `Problems.ExplorePerpetual` (read on the team) and the stopping condition |
| `exclusive-perpetual` | explore for ever, never colliding | `ExclusivePerpetualGoal` | `Problems.ExploreInfinitelyOften` (read on each robot) and the model's exclusivity condition |
| `both` | both of them | `BothGoal` | `Problems.BothGoals` |

The values `terminating` and `both` of the goal axis are shared with the family
`exploration-luminous`.  The value `both` is read from
`MobilityMatters/Problems/Exploration.lean` (`Problems.BothGoals`), and the value
`terminating` is stated here in the form the **oblivious** robots need -- the
configuration stops changing -- and related to the general terminating goal of
`Common/Goals.lean` by `terminatingGoal_iff`.  The value `exclusive-perpetual`
belongs to this family alone, and its definition is below.

The **terminating** goal is the survey's statement: "every node must be visited by at
least one robot and the robots must reach a configuration in which no robot ever moves
again".  The second half is a property of the **configuration**, not of the state of a
robot: the robots of this family are *oblivious*, they keep nothing from one cycle to
the next, so the only thing that can stop them is the configuration they are in.  The
goal is therefore "every node is visited, and the run is eventually constant", and
`terminatingGoal_iff` recovers the general form of `Common/Goals.lean` for a model that
says which robots are stopped.

The **exclusive perpetual** goal adds the **exclusivity** of the robots: no two robots
are ever on the same node, and no two robots cross the same edge in opposite directions
([Blin2010Exclusive]).  That half is a property of the *moves* of the model rather than
of the temporal goal, so it is a parameter `Excl` of the goal, exactly as
`Common/Goals.lean` does it; the component that says what exclusivity means is PENDING
in `MobilityMatters/Graphs/Robots.lean`.

## The variants, their assumptions, and the component of each

Every value of every axis of the family is defined **once**, at the most general layer it
makes sense at, and the table below says where it lives.  **PENDING** means that the
component does not exist yet, and names the layer file it will come from.

| variant | its assumptions (the survey's) | the Lean component of each |
| --- | --- | --- |
| `ring` (the **standard** variant) | dynamics=static; direction=undirected; ids=anonymous; algorithm=deterministic; scheduler=async; goal=terminating; topology=ring | dynamics: `Graphs.Static`; direction: `Graphs.Undirected`; ids: `Graphs.Anonymous`; algorithm: `Graphs.DeterministicStep`; scheduler: `Schedule.IsAsync`; goal: `TerminatingGoal` (reads `Problems.ExplorePerpetual`); topology: `Graphs.IsRing`; model: `MobilityMatters/Survey/ObliviousExploration/Models/Ring.lean` |
| `ring-ssync` | dynamics=static; direction=undirected; ids=anonymous; algorithm=deterministic; scheduler=ssync; goal=terminating; topology=ring | as above, with scheduler: `Schedule.IsSSync`; model: `MobilityMatters/Survey/ObliviousExploration/Models/RingSsync.lean` |
| `ring-randomized-ssync` | dynamics=static; direction=undirected; ids=anonymous; algorithm=randomized; scheduler=ssync; goal=terminating; topology=ring | as above, with algorithm: `Graphs.RandomizedStep`; the **success probability** ("stops correctly with probability 1", [Devismes2013Probabilistic]) is PENDING (there is no probability layer); model: `MobilityMatters/Survey/ObliviousExploration/Models/RingRandomizedSsync.lean` |
| `ring-exclusive-perpetual` | dynamics=static; direction=undirected; ids=anonymous; algorithm=deterministic; scheduler=async; goal=exclusive-perpetual; topology=ring | as above, with goal: `ExclusivePerpetualGoal`; the **exclusivity** condition is PENDING in `MobilityMatters/Graphs/Robots.lean`; model: `MobilityMatters/Survey/ObliviousExploration/Models/RingExclusivePerpetual.lean` |
| `grid` | dynamics=static; direction=undirected; ids=anonymous; algorithm=deterministic; scheduler=async; goal=terminating; topology=grid | as above, with topology: `Graphs.IsGrid`; model: `MobilityMatters/Survey/ObliviousExploration/Models/Grid.lean` |

The components live in the layers of `DESIGN.md`: `Graphs.Static`, `Graphs.Undirected`,
`Graphs.IsRing` and `Graphs.IsGrid` in `MobilityMatters/Graphs/Dynamics.lean`;
`Graphs.DeterministicStep`, `Graphs.RandomizedStep` and `Graphs.Anonymous` in
`MobilityMatters/Graphs/Agents.lean`; `Schedule.IsAsync`, `Schedule.IsSSync` and
`Schedule.IsFSync` in `MobilityMatters/Common/Schedule.lean`; `Common.IsObliviousModel`
and `Common.colours` in `MobilityMatters/Common/Memory.lean`; the specification
`Problems.ExplorePerpetual` and `Problems.ExploreInfinitelyOften` in
`MobilityMatters/Problems/Exploration.lean`.

### What is still missing (PENDING), and where it will come from

| what | why it is needed | the layer file it will come from |
| --- | --- | --- |
| the **system of the oblivious robots on a graph**: the snapshot (which nodes hold no robot, one robot, or a tower), the **frames** (the robots have no common chirality), and the action | the goals are read on the configurations of the engine, and the engine needs a system for the family | `MobilityMatters/Graphs/Robots.lean` (layer 1): the file names the components it will use (`Graphs.Robots.robotSystem`, `Graphs.Robots.hopView`, `Graphs.Robots.Exclusivity`, `Graphs.Robots.Chirality`) but it does not compile yet, so the family does not depend on it here |
| the **asynchronous execution** of the family, whose measure is a number of *moves* and not of rounds | the variants `ring` and `grid` are under **ASYNC** | with the system above, in `MobilityMatters/Graphs/Robots.lean` |
| the **model** of each variant (`model_ring`, `model_grid`, ...): the graph, the scheduler, the initial configuration, and the measures `agents` and `time` of `MobilityMatters.Formalization.Framework` | the obligations of the family (`Claims.oblivious_exploration`) are statements over such a model | `MobilityMatters/Survey/ObliviousExploration/<variant>.lean` (layer 2) |
| the **success probability** of the randomized variant | the variant asks the robots to stop *correctly with probability 1* | with the model of the variant; there is no probability layer yet |

The **preconditions** of the results -- "the algorithm must work from **every** initial
configuration in which each node holds at most one robot", "the robots know neither `n`
nor any orientation of the ring", "`k` divides `n`", "even `n`" -- are *hypotheses* of
the obligations of the family, not part of its goal; they are recorded with the
obligations in `MobilityMatters/Formalization/Claims.lean`.

## The measures of the family

The survey measures the family by two quantities (`data/problems/oblivious-exploration.json`):

* the **number of robots** `k` -- the primary measure, "number of robots needed" -- which
  is `numRobots` below;
* the **total number of moves** -- the secondary measure, "total moves" -- which is
  `totalMoves` below.  A *move* is the traversal of one edge by one robot; the number of
  moves of a round is `movesIn`.

The family has no **colours**: the robots are **oblivious**, they show no light, so the
light has a single colour (`Common.colours_unit`), and `oneNodeSystem_isObliviousModel`
checks that the toy system of this file is an **oblivious model** in the sense of
`Common/Memory.lean`.

## The defaults of the family

The **standard** variant of the family is `ring` ("Rings, ASYNC, terminating"), and its
assumption values are the **defaults** of the family: `defaultAssumptions` below, which
is exactly the list `Claims.oblivious_exploration.assumptions_ring` of the generated
obligations (`defaultAssumptions_eq_claims`).

The family **ignores** the axes `count`, `faults`, `communication`, `node-memory`,
`node-ids`, `initial` and `timing` of the model `mobile-agents-on-graphs`
(`ignoredAxes` below): the number of robots is the measure and not an assumption, the
robots do not crash, they do not communicate, they leave no mark on the nodes, the nodes
are anonymous, the initial configuration is part of the model rather than an assumption,
and the timing of the family is its own `scheduler` axis (ASYNC, SSYNC, FSYNC) rather
than the model's `timing` axis.

## What is proved here

* **The specification is read, not restated.**  `RobotExplores` is
  `Problems.ExplorePerpetual` read on the walk of a robot, `RobotExploresInfinitelyOften`
  is `Problems.ExploreInfinitelyOften` read on the same walk, and `TeamExplores` is the
  survey's "every node is visited by at least one robot".  `teamExplores_iff` and
  `teamExplores_iff_robotExplores` say how the two readings meet: with a single robot
  the team's condition *is* the survey's specification.
* **The goals are satisfiable and not vacuous.**  On the trivial instance -- one robot
  on the one-node graph, standing still -- all three goals hold
  (`terminatingGoal_trivial`, `exclusivePerpetualGoal_trivial`, `bothGoal_trivial`); and
  each of them fails on a run that does not deserve it (`terminatingGoal_not_trivial`,
  `exclusivePerpetualGoal_not_trivial`, `bothGoal_not_trivial`).
* **The two goals of the family are different tasks.**  `not_both_goals`: on a graph
  with at least two nodes, no run of the robots meets both the terminating goal and the
  exclusive perpetual goal -- a run that stops for good cannot also have every robot
  visiting every node for ever.  This is why the survey puts the two goals side by side
  on the goal axis, with the value `both` above them, and why the value `both` asks
  for two algorithms.
* **The measures.**  `numRobots` is the number of robots, `movesIn` and `totalMoves` the
  number of moves; `movesIn_pos` and `totalMoves_pos_of_new_node` are the survey's
  `Ω(n)` lower bound on the moves ("each of the `n − k` initially empty nodes must be
  entered by some robot", [Lamani2010Ring]) in the form it takes for a single node.

[Flocchini2013Ring]: https://hal.science/hal-00912499
[Lamani2010Ring]: https://arxiv.org/abs/0910.0832
[Devismes2013Probabilistic]: https://inria.hal.science/inria-00360305
[Devismes2012Grid]: https://arxiv.org/abs/1105.2461
[Blin2010Exclusive]: https://inria.hal.science/inria-00464206
[Berard2016Formal]: https://hal.sorbonne-universite.fr/hal-01344903
[Ilcinkas2019Exploration]: https://hal.science/hal-02127691
[DAngelo2015Unified]: https://inria.hal.science/hal-01168428
[Ooshita2022Ring]: https://arxiv.org/abs/1805.03965
-/

namespace MobilityMatters.Survey.ObliviousExploration

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals

variable {ι : Type*} {sys : System ι} {S : Type*}

/-! ## The run of the engine, and the robots in it -/

/-- A **run** of the Look–Compute–Move engine: one **configuration** per round.  The
goal of the family is a statement about such a run. -/
abbrev Run (sys : System ι) (S : Type*) := ℕ → Configuration sys S

/-- The **node** a robot stands on in a configuration.  For the robots of this family
the node is a node of the graph. -/
def nodeOf (cfg : Configuration sys S) (r : ι) : sys.Pos := (cfg r).1.1

/-- A node is **visited** in a configuration when some robot stands on it.  A node with
two robots on it -- a **tower** -- is visited as well, and so is a node on which a
crashed robot lies still. -/
def visitedIn (cfg : Configuration sys S) (v : sys.Pos) : Prop :=
  ∃ r, nodeOf cfg r = v

/-- The robot `r` stands on the node `v` in the configuration `cfg`. -/
def onNode (cfg : Configuration sys S) (r : ι) (v : sys.Pos) : Prop :=
  nodeOf cfg r = v

/-- A robot is **stopped** in a configuration when its internal state says so.  A model
of the family says which of its states are the stopped ones; a robot in a stopped state
does not move again.  The robots of this family are *oblivious*, so their state is
trivial and the model says instead that a robot that does not move any more is stopped
-- see `terminatingGoal_iff`. -/
def stoppedIn (Stop : S → Prop) (cfg : Configuration sys S) (r : ι) : Prop :=
  Stop (cfg r).2

/-- The **walk** of a robot: the node it stands on in each round. -/
def robotWalk (c : Run sys S) (r : ι) : ℕ → sys.Pos := fun t => nodeOf (c t) r

/-- The one robot of a team that has one. -/
noncomputable def soleRobot [Nonempty ι] : ι := Classical.choice (inferInstance : Nonempty ι)

/-! ## The survey's specification, read on the robots -/

/-- **The survey's specification, read on the walk of one robot**: the robot visits
every **node** of the graph at least once.

This is `Problems.ExplorePerpetual`, the predicate the survey tags
`-- problem: oblivious-exploration`: "every node is visited at least once; no halting
required". -/
def RobotExplores (c : Run sys S) (r : ι) : Prop :=
  Problems.ExplorePerpetual (robotWalk c r)

/-- **The survey's specification, read on the walk of one robot, in its strong
reading**: the robot visits every node infinitely often.  This is
`Problems.ExploreInfinitelyOften`, the sibling of the predicate above, and it is the
reading the **exclusive perpetual** goal asks of every robot. -/
def RobotExploresInfinitelyOften (c : Run sys S) (r : ι) : Prop :=
  Problems.ExploreInfinitelyOften (robotWalk c r)

/-- The walk of the robot `r` **visits** the node `v`: the robot stands on `v` in some
round. -/
def HitsNode (c : Run sys S) (r : ι) (v : sys.Pos) : Prop :=
  ∃ t, nodeOf (c t) r = v

/-- The survey's specification, node by node: the robot's walk visits **every** node.
This is the specification itself, read on the walk of a robot. -/
theorem RobotExplores_iff {c : Run sys S} {r : ι} :
    RobotExplores c r ↔ ∀ v, HitsNode c r v := Iff.rfl

/-- The strong reading implies the weak one: a robot that visits every node infinitely
often visits every node.  This is the survey's own theorem
`Problems.ExploreInfinitelyOften.perpetual`. -/
theorem RobotExploresInfinitelyOften.imp {c : Run sys S} {r : ι}
    (h : RobotExploresInfinitelyOften c r) : RobotExplores c r :=
  Problems.ExploreInfinitelyOften.perpetual h

/-- **The team explores the graph**: every node is visited by at least one robot.

This is the survey's statement of the family -- "every node must be visited by at least
one robot" -- that is, the specification read on the *team* rather than on one robot. -/
def TeamExplores (c : Run sys S) : Prop :=
  Goals.Exploration c visitedIn

/-- The team's condition, node by node: every node is visited by at least one robot. -/
theorem teamExplores_iff {c : Run sys S} :
    TeamExplores c ↔ ∀ v, ∃ r, HitsNode c r v := by
  constructor
  · intro h v
    obtain ⟨t, hvis⟩ := h v
    obtain ⟨r, hr⟩ := hvis
    exact ⟨r, ⟨t, hr⟩⟩
  · intro h v
    obtain ⟨r, ⟨t, ht⟩⟩ := h v
    exact ⟨t, ⟨r, ht⟩⟩

/-- **With a single robot, the team's condition is the survey's specification.**  The
predicate `Problems.ExplorePerpetual` is written for one walk; with one robot the walk
of the team *is* the walk of that robot, so the two readings coincide. -/
theorem teamExplores_iff_robotExplores {c : Run sys S} [Nonempty ι] [Subsingleton ι] :
    TeamExplores c ↔ RobotExplores c (soleRobot : ι) := by
  constructor
  · intro h v
    obtain ⟨t, hvis⟩ := h v
    obtain ⟨r, hr⟩ := hvis
    exact ⟨t, Subsingleton.elim r (soleRobot : ι) ▸ hr⟩
  · intro h v
    obtain ⟨t, ht⟩ := h v
    exact ⟨t, ⟨soleRobot, ht⟩⟩

/-! ## The goal of the family, one definition per value of the goal axis -/

/-- **Terminating exploration** -- the `terminating` value of the survey's goal axis
for the family `oblivious-exploration`: every **node** of the graph is visited by at
least one robot, and from some round on no robot moves any more.

The survey's statement: "every node must be visited by at least one robot and the
robots must reach a configuration in which no robot ever moves again".  The first half
is the survey's specification `Problems.ExplorePerpetual` read on the team
(`TeamExplores`); the second half is a property of the **configuration**, because the
robots of this family are **oblivious** and keep nothing from one cycle to the next, so
the only thing that can stop them is the configuration they are in.  The goal is
therefore "every node is visited, and the run is eventually constant";
`terminatingGoal_iff` recovers the general form of `Common/Goals.lean` for a model that
says which robots are stopped.  ([Flocchini2013Ring], §1; [Lamani2010Ring].) -/
def TerminatingGoal (c : Run sys S) : Prop :=
  Goals.Exploration c visitedIn ∧ ∃ T, ∀ t ≥ T, c t = c T

-- atlas: oblivious-exploration/goal/exclusive-perpetual
/-- **Exclusive perpetual exploration** -- the `exclusive-perpetual` value of the goal
axis: every robot visits every node infinitely often, and the robots never collide: no
two robots are ever on the same node, and no two robots cross the same edge in opposite
directions.

The first half is the survey's perpetual reading of the specification
(`Problems.ExploreInfinitelyOften`, read on the walk of each robot).  The second half
is a property of the *moves* of the model rather than of the temporal goal, so it is
the parameter `Excl`: the model says what exclusivity means.  It is PENDING in
`MobilityMatters/Graphs/Robots.lean` (`Graphs.Robots.Exclusive` and
`Graphs.Robots.EdgeExclusive`).  ([Blin2010Exclusive]; [Berard2016Formal].) -/
def ExclusivePerpetualGoal (c : Run sys S) (Excl : Prop) : Prop :=
  Goals.ExclusivePerpetualExploration c onNode Excl

/-- **Both goals** -- the `both` value of the goal axis: the terminating goal and the
exclusive perpetual goal are both to be met.

The survey allows the two goals to be met by two different algorithms ("Solve both
terminating and exclusive perpetual exploration with the stated resources (possibly
with two algorithms)"), and the conjunction is the shape the survey's data uses
(`Problems.BothGoals`). -/
def BothGoal (c : Run sys S) (Excl : Prop) : Prop :=
  Problems.BothGoals (TerminatingGoal c) (ExclusivePerpetualGoal c Excl)

/-! ## The readings agree -/

/-- The terminating goal **visits every node**: it is the survey's specification
`Problems.ExplorePerpetual`, read on the team. -/
theorem TerminatingGoal.teamExplores {c : Run sys S} (h : TerminatingGoal c) :
    TeamExplores c :=
  h.1

/-- The exclusive perpetual goal **visits every node**, and it does so through every
robot: this is the survey's specification read on each robot. -/
theorem ExclusivePerpetualGoal.robotExplores {c : Run sys S} {Excl : Prop}
    (h : ExclusivePerpetualGoal c Excl) (r : ι) : RobotExplores c r := by
  have hinf : ∀ v, InfinitelyOften c (fun cfg => onNode cfg r v) := h.1 r
  exact RobotExploresInfinitelyOften.imp hinf

/-- The exclusive perpetual goal **visits every node** by some robot. -/
theorem ExclusivePerpetualGoal.teamExplores {c : Run sys S} {Excl : Prop}
    [Nonempty ι] (h : ExclusivePerpetualGoal c Excl) : TeamExplores c := by
  intro v
  obtain ⟨t', ht', hon⟩ := h.1 (soleRobot : ι) v 0
  exact ⟨t', ⟨soleRobot, hon⟩⟩

/-- **The terminating goal of the family is the general terminating goal of
`Common/Goals.lean`**, read on the configurations of the engine.

* `hstable`: a model of the family says that the robots that are stopped do not move:
  a stopped robot keeps its node.  This is what makes "the robots stop" mean "the
  configuration stops changing".
* `hstop`: and that a robot that does not move any more is stopped.

Under those two properties of the model, "every node is visited and the configuration
is eventually constant" is exactly "every node is visited and from some round on every
robot is stopped". -/
theorem terminatingGoal_iff {c : Run sys S} {Stop : S → Prop}
    (hstable : ∀ t, (∀ r, stoppedIn Stop (c t) r) → c (t + 1) = c t)
    (hstop : ∀ t r, (∀ t' ≥ t, nodeOf (c t') r = nodeOf (c t) r) → stoppedIn Stop (c t) r) :
    TerminatingGoal c ↔
      Goals.TerminatingExploration c visitedIn (fun cfg r => stoppedIn Stop cfg r) := by
  constructor
  · intro h
    obtain ⟨hexpl, ⟨T, hT⟩⟩ := h
    refine ⟨hexpl, ⟨T, ?_, trivial⟩⟩
    intro t ht r
    refine hstop t r ?_
    intro t' ht'
    have h1 : c t' = c T := hT t' (by omega)
    have h2 : c t = c T := hT t (by omega)
    rw [h1, h2]
  · intro h
    obtain ⟨hexpl, hterm⟩ := h
    obtain ⟨T', hT'⟩ := Goals.Terminating.eventuallyConstant hstable hterm
    exact ⟨hexpl, ⟨T', hT'⟩⟩

/-- **The two goals of the family are different tasks.**  On a graph with at least two
nodes, no run of the robots meets both the terminating goal and the exclusive
perpetual goal: a run that stops for good keeps every robot on one node for ever, and
so no robot visits the other nodes.

This is why the survey puts the two goals side by side on the goal axis, with the value
`both` above them, and why the value `both` asks for two algorithms
([Ilcinkas2019Exploration]). -/
theorem not_both_goals {c : Run sys S} {Excl : Prop} [Nonempty ι]
    (hnode : ∃ v w : sys.Pos, v ≠ w) :
    ¬ (TerminatingGoal c ∧ ExclusivePerpetualGoal c Excl) := by
  rintro ⟨⟨-, ⟨T, hT⟩⟩, hperp⟩
  obtain ⟨v, w, hvw⟩ := hnode
  have hne : ∃ q : sys.Pos, q ≠ nodeOf (c T) (soleRobot : ι) := by
    by_cases hp : nodeOf (c T) (soleRobot : ι) = v
    · refine ⟨w, ?_⟩
      intro hq
      exact hvw (hp.symm.trans hq.symm)
    · refine ⟨v, ?_⟩
      intro hq
      exact hp hq.symm
  obtain ⟨q, hq⟩ := hne
  have hconst : ∀ t ≥ T, nodeOf (c t) (soleRobot : ι) = nodeOf (c T) (soleRobot : ι) := by
    intro t ht
    have h1 : c t = c T := hT t ht
    rw [h1]
  have hno : ∀ t ≥ T, ¬ onNode (c t) (soleRobot : ι) q := by
    intro t ht hon
    have hon' : nodeOf (c t) (soleRobot : ι) = q := hon
    have h1 := hconst t ht
    rw [h1] at hon'
    exact hq hon'.symm
  obtain ⟨hinf, -⟩ := hperp
  obtain ⟨t', ht', hon⟩ := hinf (soleRobot : ι) q T
  have hon' : nodeOf (c t') (soleRobot : ι) = q := hon
  exact hno t' ht' hon'

/-! ## The measures of the family -/

/-- The **number of robots** `k`: the primary measure of the family, "number of robots
needed". -/
def numRobots (ι : Type*) [Fintype ι] : ℕ := Fintype.card ι

/-- A team of `k` robots has `k` robots. -/
theorem numRobots_fin (k : ℕ) : numRobots (Fin k) = k := by simp [numRobots]

/-- The **number of moves** the robots make between the rounds `t` and `t + 1`: the
number of robots that change node.  A *move* is the traversal of one edge by one robot. -/
noncomputable def movesIn (c : Run sys S) (t : ℕ) [Fintype ι] : ℕ :=
  ∑ r : ι, if nodeOf (c (t + 1)) r = nodeOf (c t) r then 0 else 1

/-- The **total number of moves** the robots make in the first `T` rounds.  This is the
survey's second measure of the family, "total moves". -/
noncomputable def totalMoves (c : Run sys S) (T : ℕ) [Fintype ι] : ℕ :=
  ∑ t ∈ Finset.range T, movesIn c t

/-- A round in which no robot changes node has no move. -/
theorem movesIn_of_still {c : Run sys S} {t : ℕ} [Fintype ι]
    (h : ∀ r, nodeOf (c (t + 1)) r = nodeOf (c t) r) : movesIn c t = 0 := by
  simp [movesIn, h]

/-- **A round in which a robot changes node has at least one move.** -/
theorem movesIn_pos {c : Run sys S} {t : ℕ} [Fintype ι] {r : ι}
    (h : nodeOf (c (t + 1)) r ≠ nodeOf (c t) r) : 0 < movesIn c t := by
  have hmem : (Finset.univ : Finset ι).sum
        (fun r' => if nodeOf (c (t + 1)) r' = nodeOf (c t) r' then 0 else 1) ≥
      (if nodeOf (c (t + 1)) r = nodeOf (c t) r then 0 else 1) :=
    Finset.single_le_sum (s := (Finset.univ : Finset ι))
      (f := fun r' => if nodeOf (c (t + 1)) r' = nodeOf (c t) r' then 0 else 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have hsame : movesIn c t = (Finset.univ : Finset ι).sum
      (fun r' => if nodeOf (c (t + 1)) r' = nodeOf (c t) r' then 0 else 1) := rfl
  rw [hsame]
  simp [h] at hmem
  omega

/-- **The survey's `Ω(n)` lower bound on the moves**, in the form it takes for a single
node: a node that no robot stands on at the beginning, and that some robot stands on
later, must have been *entered*, and entering a node costs a move.  ("Each of the
`n − k` initially empty nodes must be entered by some robot", [Lamani2010Ring].) -/
theorem totalMoves_pos_of_new_node {c : Run sys S} {v : sys.Pos} {t : ℕ} [Fintype ι]
    (hv0 : ¬ visitedIn (c 0) v) (hvt : visitedIn (c t) v) :
    0 < totalMoves c t := by
  have hex : ∃ s, visitedIn (c s) v := ⟨t, hvt⟩
  have hfind : visitedIn (c (Nat.find hex)) v := Nat.find_spec hex
  have hfind_le : Nat.find hex ≤ t := Nat.find_min' hex hvt
  have hfirst : ∀ s < Nat.find hex, ¬ visitedIn (c s) v := by
    intro s hs hsv
    have hle : Nat.find hex ≤ s := Nat.find_min' hex hsv
    omega
  have hpos : 0 < Nat.find hex := by
    by_contra h
    have hz : Nat.find hex = 0 := Nat.eq_zero_of_not_pos h
    rw [hz] at hfind
    exact hv0 hfind
  obtain ⟨r, hr⟩ := hfind
  have hnotprev : ¬ visitedIn (c (Nat.find hex - 1)) v := by
    intro h
    exact hfirst (Nat.find hex - 1) (by omega) h
  have hr' : nodeOf (c ((Nat.find hex - 1) + 1)) r = v := by
    have hstep : (Nat.find hex - 1) + 1 = Nat.find hex := by omega
    rw [hstep]
    exact hr
  have hne' : nodeOf (c (Nat.find hex - 1)) r ≠ v := by
    intro hcon
    exact hnotprev ⟨r, hcon⟩
  have hne : nodeOf (c ((Nat.find hex - 1) + 1)) r ≠ nodeOf (c (Nat.find hex - 1)) r := by
    intro hcon
    exact hne' (hcon.symm.trans hr')
  have hmove : 0 < movesIn c (Nat.find hex - 1) := movesIn_pos (t := Nat.find hex - 1) hne
  have hlt : Nat.find hex - 1 < t := by omega
  have hsum : totalMoves c t ≥ movesIn c (Nat.find hex - 1) := by
    have h2 : movesIn c (Nat.find hex - 1) ≤ ∑ x ∈ Finset.range t, movesIn c x :=
      Finset.single_le_sum (s := (Finset.range t : Finset ℕ))
        (f := fun x => movesIn c x) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
    exact h2
  omega

/-! ## The defaults of the family -/

/-- The **default values** of the family's assumptions: the values of the survey's
**standard** variant, `ring` ("Rings, ASYNC, terminating").  The assembler of the family
fills these values in for the axes a variant does not mention. -/
def defaultAssumptions : MobilityMatters.Formalization.Assumptions :=
  [("algorithm", "deterministic"), ("direction", "undirected"), ("dynamics", "static"),
   ("goal", "terminating"), ("scheduler", "async"), ("topology", "ring")]

/-- The **axes the family ignores**: the axes of the model `mobile-agents-on-graphs`
that the family does not use.  The number of robots is a measure and not an assumption,
the robots do not crash, they do not communicate, they leave no mark on the nodes, the
nodes are anonymous, the initial configuration is part of the model rather than an
assumption, and the timing of the family is its own `scheduler` axis (ASYNC, SSYNC,
FSYNC) rather than the model's `timing` axis. -/
def ignoredAxes : List String :=
  ["count", "faults", "communication", "node-memory", "node-ids", "initial", "timing"]

/-! ## A trivial instance: one robot on the one-node graph -/

/-- A **toy system**: one robot on the one-node graph.  The robot has no state (the
robots of this family are **oblivious**), no light, and an empty snapshot: it sees the
positions of the robots and nothing else.  Its Move leaves it where it is. -/
def oneNodeSystem : System (Fin 1) where
  Pos := Fin 1
  Light := Unit
  Snap := Unit
  Act := Unit
  Adv := Unit
  look := fun _ _ _ => ()
  move := fun _ c i _ => (c i).1

/-- The **toy algorithm** of the one-node system: the robot does nothing, in every
round. -/
def oneNodeAlg : Algorithm oneNodeSystem Unit where
  init := ()
  initLight := ()
  compute := fun _ _ => ((), (), ())

/-- The **trivial execution**: the robot stands on the only node of the one-node graph
for ever.  Every round is fully synchronous: the robot is the only one, and it acts in
every round. -/
def oneNodeExec : Execution oneNodeSystem oneNodeAlg where
  conf := fun _ i => (((⟨0, by omega⟩ : Fin 1), ()), ())
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [step, oneNodeSystem, oneNodeAlg, Set.mem_univ]

/-- The configurations of the trivial execution: the run of the family on the one-node
graph. -/
def oneNodeRun : Run oneNodeSystem Unit := oneNodeExec.conf

/-- The trivial execution is fully synchronous: the robot acts in every round. -/
theorem oneNodeExec_isFSync : ExecUnder Schedule.IsFSync oneNodeExec := by
  simp [ExecUnder, oneNodeExec, Schedule.IsFSync]

/-- The toy system **is** an oblivious model: the robots have no state, no light, and
the view reads no light at all.  This is the memory axis value `oblivious` that the
family is about ([Suzuki1999Formation], §2; [Flocchini2013Ring], §1). -/
theorem oneNodeSystem_isObliviousModel : Common.IsObliviousModel (sys := oneNodeSystem) (S := Unit) := by
  refine ⟨rfl, rfl, ?_⟩
  intro adv c c' i _ _
  rfl

/-- The light of the toy system is `Unit`: the robots of this family show **no light**,
that is, they have a single colour (`Common.colours_unit`). -/
theorem oneNodeSystem_light : oneNodeSystem.Light = Unit := rfl

/-! ## The goals are satisfiable on a trivial instance -/

/-- **The terminating goal is satisfiable**: on the one-node graph the single robot
stands on the only node for ever: every node is visited, and the configuration does not
change any more. -/
theorem terminatingGoal_trivial : TerminatingGoal oneNodeRun := by
  constructor
  · intro v
    have hvlt : v.val < 1 := v.isLt
    refine ⟨0, ⟨(0 : Fin 1), ?_⟩⟩
    apply Fin.ext
    simp [nodeOf, oneNodeRun, oneNodeExec]
    omega
  · refine ⟨0, ?_⟩
    intro t ht
    rfl

/-- **The exclusive perpetual goal is satisfiable**: on the one-node graph the single
robot stands on the only node in every round, so it visits every node infinitely often;
and with one robot there is no collision to avoid. -/
theorem exclusivePerpetualGoal_trivial : ExclusivePerpetualGoal oneNodeRun True := by
  constructor
  · intro r v t
    refine ⟨t, le_rfl, ?_⟩
    apply Fin.ext
    simp [nodeOf, oneNodeRun, oneNodeExec]
    omega
  · trivial

/-- **Both goals are satisfiable**: the trivial execution meets the terminating goal
and the exclusive perpetual goal at once. -/
theorem bothGoal_trivial : BothGoal oneNodeRun True :=
  ⟨terminatingGoal_trivial, exclusivePerpetualGoal_trivial⟩

/-! ## The goals are not vacuous -/

/-- A **toy system with two nodes**: one robot, and an action that says whether the
robot goes to the other node. -/
def twoNodeSystem : System (Fin 1) where
  Pos := Fin 2
  Light := Unit
  Snap := Unit
  Act := Bool
  Adv := Unit
  look := fun _ _ _ => ()
  move := fun _ c i a => if a then ⟨((c i).1.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ else (c i).1

/-- The first node of the two-node toy graph. -/
def node0 : twoNodeSystem.Pos := ⟨0, by norm_num⟩

/-- The second node of the two-node toy graph. -/
def node1 : twoNodeSystem.Pos := ⟨1, by norm_num⟩

/-- The **walk run**: the robot walks from one node to the other for ever.  It never
stops, so the configuration never settles, and it does not meet the terminating goal. -/
def walkRun : Run twoNodeSystem Unit :=
  fun t _ => ((⟨t % 2, Nat.mod_lt _ (by omega)⟩, ()), ())

/-- The **still run**: the robot stands on the first node for ever.  It never visits the
second node, so it does not meet the exclusive perpetual goal. -/
def stillRun : Run twoNodeSystem Unit :=
  fun _ _ => ((node0, ()), ())

/-- **The terminating goal is not vacuous**: a robot that walks for ever never settles,
and so it does not meet the terminating goal, even though it visits every node of the
two-node graph. -/
theorem terminatingGoal_not_trivial : ¬ TerminatingGoal walkRun := by
  rintro ⟨-, ⟨T, hT⟩⟩
  have h1 : walkRun (T + 1) = walkRun T := hT (T + 1) (by omega)
  have h2 : (⟨(T + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = ⟨T % 2, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    have h2' := congrArg (fun f => (f (0 : Fin 1)).1.1) h1
    simp [walkRun] at h2'
    exact congrArg Fin.val h2'
  have h3 : (T + 1) % 2 = T % 2 := congrArg Fin.val h2
  omega

/-- The terminating goal is not true of every run. -/
theorem terminatingGoal_not_trivial_of_all :
    ¬ (∀ c : Run twoNodeSystem Unit, TerminatingGoal c) :=
  fun h => terminatingGoal_not_trivial (h walkRun)

/-- **The exclusive perpetual goal is not vacuous**: a robot that stands still on one
node never visits the other one, and so it does not meet the exclusive perpetual goal. -/
theorem exclusivePerpetualGoal_not_trivial : ¬ ExclusivePerpetualGoal stillRun True := by
  rintro ⟨hinf, -⟩
  obtain ⟨t', ht', hon⟩ := hinf (0 : Fin 1) node1 0
  have hon' : nodeOf (stillRun t') (0 : Fin 1) = node1 := hon
  have hval : (nodeOf (stillRun t') (0 : Fin 1)).val = 0 := rfl
  have hval' : node1.val = 1 := rfl
  have hon'' : (nodeOf (stillRun t') (0 : Fin 1)).val = node1.val := congrArg Fin.val hon'
  rw [hval, hval'] at hon''
  omega

/-- The exclusive perpetual goal is not true of every run. -/
theorem exclusivePerpetualGoal_not_trivial_of_all :
    ¬ (∀ c : Run twoNodeSystem Unit, ExclusivePerpetualGoal c True) :=
  fun h => exclusivePerpetualGoal_not_trivial (h stillRun)

/-- **Both goals are not vacuous**: the walking run does not meet the terminating goal,
and so it does not meet the conjunction of the two. -/
theorem bothGoal_not_trivial : ¬ BothGoal walkRun True :=
  fun h => terminatingGoal_not_trivial h.1

/-- Both goals are not true of every run. -/
theorem bothGoal_not_trivial_of_all :
    ¬ (∀ c : Run twoNodeSystem Unit, BothGoal c True) :=
  fun h => bothGoal_not_trivial (h walkRun)

end MobilityMatters.Survey.ObliviousExploration
