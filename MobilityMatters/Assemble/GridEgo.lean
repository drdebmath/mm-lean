module

public import MobilityMatters.Assemble.GraphRobots
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Base

@[expose] public section

/-!
# The egocentric grid engine (12 Nov 2026, defect queue item 33)

The generic grid system of `Assemble/GraphRobots.lean` (`gridSystem`) reads the view through a
symmetry of the *finite* grid (the identity and the half turn, plus the quarter turns on a square
grid), so a robot knew its own coordinates up to that symmetry.  The survey's myopic robots see
only what lies within `φ` of them, in a local frame ([Nagahama2022Grid] §2: "robots do not know m
or n … robots cannot access the global directions"; [Rauch2021Chirality]; [Bramas2026AsyncGrid]).
This engine is egocentric, as `Graphs.triSystem` is for the triangular grid:

* **Nodes** `Fin a × Fin b` (rows, columns), read as `ℤ × ℤ`; two nodes are neighbours when they
  differ by one in one coordinate; the graph distance on a full grid is the Manhattan distance
  (`mNorm`).
* **Frames** (`GFrame`): the eight symmetries of the square, a rotation by `turns` quarter turns
  after a reflection when `mirror` holds; with a common chirality the adversary may use the four
  rotations only (`GFrame.Oriented`).  It chooses a frame for every robot in every round.
* **View** (`egoView`): the local names (displacements through the frame) of the nodes within
  distance `φ`, and the colours of the robots on them; the robot is at the origin.
* **Move**: to the neighbour whose local name the program chose (a name that is no neighbour
  leaves the robot where it is).
* **Designated start with colours** (`perRobotLights`): where the source's designated start fixes
  the colours of the robots (a reviewed table of the generator, with the source's sentence), the
  program gives each robot its initial light (`startLights`); elsewhere every robot starts with
  `initLight`.

The goals, the environment (faults, exclusivity) and the measures are those of `gridModel`.

Since 13 Nov 2026 (stage 3 of the split by assumption) the grid variants on this engine are
composed from the files of their own assumptions (`Assumptions/Model/Topology/GridEgo.lean`); the
frames, the view, the system and the programs moved verbatim to `Topology/GridEgo/Base.lean`, and
this file keeps the assembler that reads the axes as the **reference**:
`Assemble/GraphRobots/SplitCheck.lean` proves that the composed models are the ones assembled here
(`assemble_eq_gridEgo`).
-/

namespace MobilityMatters.Assemble.GridEgo

open MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphRobots

/-- **Admissible**: the memory axis (one state: the light is the only memory, items 28, 32), and
the designated start with one colour for all unless the source's start fixes the colours. -/
def EgoAlgorithm.Admissible (axes : GraphRobotAxes) (perRobotLights : Bool)
    (alg : EgoAlgorithm) : Prop :=
  (axes.memory = .none → alg.colours = 1 ∧ alg.states = 1) ∧
    (axes.memory = .both → 1 ≤ alg.colours) ∧
    alg.states = 1 ∧
    (perRobotLights = false → ∀ i, alg.program.startLights i = alg.program.initLight)

/-- **The start configuration** under a start policy: the designated start places the robots and
gives them their designated lights; a start of the adversary gives every robot `initLight`. -/
noncomputable def EgoProgram.startConfig (p : EgoProgram c K) (s : StartPolicy)
    (w : GridRobotInstance) (φ : ℕ) :
    Configuration (egoSystem w.a w.b φ (Fin c) p.robots) (Fin K) :=
  fun i => ((s.pick (p.initPos w.a w.b w.ha w.hb) (w.start p.robots) i,
    match s with
    | .designated => p.startLights i
    | _ => p.initLight), p.init)

/-- **The environment**: the four rotations under a common chirality, exclusivity, faults. -/
def egoEnv (axes : GraphRobotAxes) {c K : ℕ} {p : EgoProgram c K} {a b φ : ℕ}
    (e : EgoProgram.Run p a b φ) : Prop :=
  (∀ t i, axes.chirality = .common → (e.adv t i).Oriented) ∧
    (axes.exclusivity = .exclusive →
      ∀ (t : ℕ) (i j : Fin p.robots), i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1) ∧
    (axes.faults = .none → NoFaults e) ∧
    (axes.faults = .crash → CrashFaults axes.crashes e) ∧
    (axes.faults = .weakByzantine → Byzantine axes.crashes e) ∧
    (axes.faults = .strongByzantine → Byzantine axes.crashes e)

/-- **The goal**, as `gridGoal` (termination read on the configuration, item 32). -/
def egoGoal (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind)
    {c K : ℕ} {p : EgoProgram c K} {a b φ : ℕ} (e : EgoProgram.Run p a b φ) : Prop :=
  match family with
  | .explorationLuminous =>
    match kind with
    | .terminating => Survey.ObliviousExploration.TerminatingGoal e.conf
    | .perpetual =>
      ∀ d : CrashData e, AtMostFaulty axes.crashes d.crashed →
        Survey.ExplorationLuminous.PerpetualGoalWithCrashes e.conf
          (fun t r => r ∉ d.crashed ∨ d.crashAt r > t)
    | .both =>
      Problems.BothGoals (Survey.ObliviousExploration.TerminatingGoal e.conf)
        (Survey.ExplorationLuminous.PerpetualGoal e.conf)
    | .exclusivePerpetual => False
  | .obliviousExploration =>
    match kind with
    | .terminating => Survey.ObliviousExploration.TerminatingGoal e.conf
    | .exclusivePerpetual =>
      Survey.ObliviousExploration.ExclusivePerpetualGoal e.conf (runExclusive e)
    | .both => Survey.ObliviousExploration.BothGoal e.conf (runExclusive e)
    | .perpetual => False
  | .ringDeployment => False

/-- **The task**: every run the environment allows, from the start of the variant's policy, meets
the goal. -/
def egoTask (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind)
    (alg : EgoAlgorithm) (w : GridRobotInstance) : Prop :=
  ∀ e : EgoProgram.Run alg.program w.a w.b (axes.visibility.range),
    e.conf 0 = alg.program.startConfig axes.start w (axes.visibility.range) →
    egoEnv axes e → Scheduler.holdsRun axes.scheduler e → egoGoal axes family kind e

/-- **The model of a grid variant**, egocentric; `perRobotLights` from the reviewed table. -/
noncomputable def assemble (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (perRobotLights : Bool) : Model where
  assumptions := axesToAssumptions axes goal
  World := GridRobotInstance
  Algo := { alg : EgoAlgorithm // alg.Admissible axes perRobotLights }
  goal alg w := egoTask axes goal.family goal.goal alg.1 w
  Solves alg w := egoTask axes goal.family goal.goal alg.1 w
  team _ := 0
  size w := w.a * w.b
  edges w := w.a * (w.b - 1) + w.b * (w.a - 1)
  degree w := if w.a ≤ 2 ∧ w.b ≤ 2 then 2 else if w.a ≤ 2 ∨ w.b ≤ 2 then 3 else 4
  agents alg := alg.1.team
  colours alg := alg.1.colours
  bits alg _ := bits (S := Fin alg.1.states)
  time _ _ := 0
  admits alg w := axes.start.ok (w.start alg.1.team)

/-- **The assembled grid model carries the assumptions of its axes**: for any axes `axes`, goal `goal` and per-robot-lights flag `p`, the `assumptions` field of `assemble axes goal p` is `axesToAssumptions axes goal`. Holds by `rfl`, from the definition of `assemble`. -/
theorem assemble_assumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal) (p : Bool) :
    (assemble axes goal p).assumptions = axesToAssumptions axes goal := rfl

end MobilityMatters.Assemble.GridEgo
