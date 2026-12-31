module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Graphs.Robots

@[expose] public section

/-!
# The robots on graphs: the topology `grid`: the instances, the programs and the system

The declarations of the grid that read no axis, moved verbatim from
`Assemble/GraphRobots/Grid.lean` on 13 Nov 2026 (stage 3 of the split by assumption, full names
unchanged).  They are shared by the old engine (`Grid.lean`), the composed topology of the grid
with the papers' whole view (`Topology/GridWholeView.lean`) and the egocentric grid
(`Topology/GridEgo.lean`, whose instances are these).
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open AtlasAxis

/-! ## The model of the robots on a grid

The **grid** of `a` rows and `b` columns is the graph `gridGraph a b` of
`Graphs/Dynamics.lean`.  It has a distance -- the Manhattan distance
(`Graphs.gridDist`), a hop distance of the grid
(`Graphs.gridDist_isHopDistance`) -- and a group of frames -- the symmetries of
the grid (`Graphs.gridRotations`), the rotations of the grid being the frames
the adversary may use when the robots agree on the chirality
(`Graphs.GridChirality.Allowed`).

The model of a variant whose topology is `grid` is the model built here: the
instances are grids, the programs are programs on grids, and the environment
reads the frames from the symmetries of the grid. -/

/-- The **grid** of `a` rows and `b` columns: the grid graph of
`Graphs/Dynamics.lean`. -/
abbrev RobotGrid (a b : ℕ) : SimpleGraph (Fin a × Fin b) := Graphs.gridGraph a b

/-- An **instance** of the two exploration families on a grid: a grid of `a` rows
and `b` columns.

As for the rings, the team is a measure of the *algorithm*; the instance carries
the adversary's placement for a team of every size, and the start policy of the
variant says whether it or the program's (`GridRobotProgram.initPos`) is used. -/
structure GridRobotInstance where
  /-- the number of rows of the grid -/
  a : ℕ
  /-- the number of columns of the grid -/
  b : ℕ
  /-- the grid has at least one row -/
  ha : 1 ≤ a
  /-- the grid has at least one column -/
  hb : 1 ≤ b
  /-- the **placement** the adversary chooses for a team of every size (read when
  the start policy is not `designated`, S5) -/
  start : ∀ (k : ℕ), Fin k → Fin a × Fin b

/-- A **program** of the robots on a grid, with `c` colours and `K` states: the
Look–Compute–Move program every robot runs, one per grid of `a` rows and `b` columns.

* `robots` is the number of robots the program uses -- the measure `k`;
* `initPos` is the **initial configuration** the program prescribes: the node
  every robot starts on, on a grid of `a` rows and `b` columns;
* `compute` is the *Compute* phase.  It **reads the sides `a`, `b`**: its view is typed by
  `Fin a × Fin b`, the global names of the nodes.  This is faithful only for the models whose
  robots see the whole grid (`Topology/GridWholeView.lean`, the papers' whole view), where the
  sides can be read off the view anyway; finding GR3 (hub task #1513, coordinator ruling of
  8 Dec 2026, item C2) does not apply to them.  The egocentric programs of the survey's uniform
  algorithms ([Bramas2026AsyncGrid] §2 p. 3) are `EgoProgram` (`Topology/GridEgo/Base.lean`),
  whose *Compute* phase drops the sides by item C1 of the same ruling. -/
structure GridRobotProgram (c K : ℕ) where
  /-- the number of robots the program uses -- the measure `k` -/
  robots : ℕ
  /-- the **initial configuration** the program prescribes -/
  initPos : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → Fin robots → Fin a × Fin b
  /-- the internal state before the first round -/
  init : Fin K
  /-- the colour a robot shows before its first Compute -/
  initLight : Fin c
  /-- the *Compute* phase -/
  compute : ∀ (a b : ℕ), Fin K → Graphs.HopView (Fin a × Fin b) (Fin c) →
    Fin K × Fin c × Graphs.RobotAct (Fin a × Fin b)
  /-- the states of a robot that has stopped for good -/
  stopped : Fin K → Prop
  /-- a stopped robot does not move and keeps its state -/
  staysWhenStopped : ∀ (a b : ℕ) (s : Fin K) (v : Graphs.HopView (Fin a × Fin b) (Fin c)),
    stopped s → (compute a b s v).1 = s ∧ (compute a b s v).2.2 = .stay

/-- An **algorithm** of the two exploration families on a grid. -/
structure GridRobotAlgorithm where
  /-- the number of colours of the light -/
  colours : ℕ
  /-- the number of states of a robot -/
  states : ℕ
  /-- the program -/
  program : GridRobotProgram colours states

/-- The **team** of an algorithm on a grid: the number of robots it uses. -/
def GridRobotAlgorithm.team (alg : GridRobotAlgorithm) : ℕ := alg.program.robots

/-- The **system** of the robots on a grid of `a` rows and `b` columns: the
φ-hop view, the frames of the adversary and the moves of `Graphs/Robots.lean`. -/
def gridSystem (a b : ℕ) (φ : ℕ) (C : Type*) (k : ℕ) : System (Fin k) :=
  Graphs.robotSystem (RobotGrid a b) (Graphs.gridDist_isHopDistance a b) φ C (Fin k)

/-- The **algorithm** a program gives on a grid of `a` rows and `b` columns. -/
def GridRobotProgram.toAlgorithm (p : GridRobotProgram c K) (a b : ℕ) (φ : ℕ) :
    Algorithm (gridSystem a b φ (Fin c) p.robots) (Fin K) where
  init := p.init
  initLight := p.initLight
  compute := fun s v => p.compute a b s v

/-- The **initial configuration** a program prescribes on a grid of `a` rows and
`b` columns. -/
def GridRobotProgram.initialConfig (p : GridRobotProgram c K) (a b : ℕ) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (φ : ℕ) : Configuration (gridSystem a b φ (Fin c) p.robots) (Fin K) :=
  initialConfiguration (gridSystem a b φ (Fin c) p.robots) (p.toAlgorithm a b φ)
    (p.initPos a b ha hb)

/-- The **execution** of a program on a grid of `a` rows and `b` columns. -/
abbrev GridRobotProgram.Execution (p : GridRobotProgram c K) (a b : ℕ) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (φ : ℕ) : Type :=
  Common.Execution (gridSystem a b φ (Fin c) p.robots) (p.toAlgorithm a b φ)

/-- A **run** of a program on a grid (S1): a relaxed execution. -/
abbrev GridRobotProgram.Run (p : GridRobotProgram c K) (a b : ℕ) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (φ : ℕ) : Type :=
  RelaxedExecution (gridSystem a b φ (Fin c) p.robots) (p.toAlgorithm a b φ)

end MobilityMatters.Assemble.GraphRobots
