module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Graphs.TriangularGrid

@[expose] public section

/-!
# The robots on graphs: the topology `triangular`: the instances, the programs and the system

The declarations of the topology that the old engine (`Assemble/GraphRobots/Triangular.lean`) shares with
the composed models, moved verbatim from it on 13 Nov 2026 (full names unchanged).  The
assembler of the topology, from the meanings of the assumptions, is `Topology/Triangular.lean`; keeping
it in its own file means that a change of the assembler rebuilds the variants on this topology
only, and not the old engine.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open AtlasAxis

/-- An **instance** of the two exploration families on a triangular grid: a grid of
`a` columns of `b` nodes, each at least three (the smallest grid with a node of
degree six).

As for the rings, the team is a measure of the *algorithm*; the instance carries the
adversary's placement for a team of every size, and the start policy of the variant
says whether it or the program's (`TriRobotProgram.initPos`) is used. -/
structure TriRobotInstance where
  /-- the number of columns of the triangular grid -/
  a : ℕ
  /-- the number of nodes of each column -/
  b : ℕ
  /-- the grid has at least three columns -/
  ha : 3 ≤ a
  /-- every column has at least three nodes -/
  hb : 3 ≤ b
  /-- the **placement** the adversary chooses for a team of every size (read when
  the start policy is not `designated`, S5) -/
  start : ∀ (k : ℕ), Fin k → Fin a × Fin b

/-- A **program** of the robots on a triangular grid, with `c` colours and `K`
states: the Look–Compute–Move program every robot runs, for every triangular grid, as
the survey's algorithms are uniform (they know neither the sides nor the number of
robots).

* `robots` is the number of robots the program uses -- the measure `k`;
* `initPos` is the **initial configuration** the program prescribes;
* `compute` is the *Compute* phase, uniform in the two sides of the grid; its view and
  its action are written in the **local names** of the robot's frame (vectors of
  `ℤ × ℤ`). -/
structure TriRobotProgram (c K : ℕ) where
  /-- the number of robots the program uses -- the measure `k` -/
  robots : ℕ
  /-- the **initial configuration** the program prescribes -/
  initPos : ∀ (a b : ℕ), 3 ≤ a → 3 ≤ b → Fin robots → Fin a × Fin b
  /-- the internal state before the first round -/
  init : Fin K
  /-- the colour a robot shows before its first Compute -/
  initLight : Fin c
  /-- the *Compute* phase -/
  compute : ∀ (a b : ℕ), Fin K → Graphs.HopView (ℤ × ℤ) (Fin c) →
    Fin K × Fin c × Graphs.RobotAct (ℤ × ℤ)
  /-- the states of a robot that has stopped for good -/
  stopped : Fin K → Prop
  /-- a stopped robot does not move and keeps its state -/
  staysWhenStopped : ∀ (a b : ℕ) (s : Fin K) (v : Graphs.HopView (ℤ × ℤ) (Fin c)),
    stopped s → (compute a b s v).1 = s ∧ (compute a b s v).2.2 = .stay

/-- An **algorithm** of the two exploration families on a triangular grid. -/
structure TriRobotAlgorithm where
  /-- the number of colours of the light -/
  colours : ℕ
  /-- the number of states of a robot -/
  states : ℕ
  /-- the program -/
  program : TriRobotProgram colours states

/-- The **team** of an algorithm on a triangular grid: the number of robots it uses. -/
def TriRobotAlgorithm.team (alg : TriRobotAlgorithm) : ℕ := alg.program.robots

/-- The **system** of the robots on a triangular grid of `a` columns of `b` nodes: the
egocentric φ-hop view, the frames of the adversary and the moves of
`Graphs/TriangularGrid.lean`. -/
noncomputable def triSystem (a b : ℕ) (φ : ℕ) (C : Type*) (k : ℕ) : System (Fin k) :=
  Graphs.triSystem a b φ C k

/-- The **algorithm** a program gives on a triangular grid of `a` columns of `b` nodes. -/
noncomputable def TriRobotProgram.toAlgorithm (p : TriRobotProgram c K) (a b : ℕ) (φ : ℕ) :
    Algorithm (triSystem a b φ (Fin c) p.robots) (Fin K) where
  init := p.init
  initLight := p.initLight
  compute := fun s v => p.compute a b s v

/-- The **initial configuration** a program prescribes on a triangular grid. -/
noncomputable def TriRobotProgram.initialConfig (p : TriRobotProgram c K) (a b : ℕ)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (φ : ℕ) :
    Configuration (triSystem a b φ (Fin c) p.robots) (Fin K) :=
  initialConfiguration (triSystem a b φ (Fin c) p.robots) (p.toAlgorithm a b φ)
    (p.initPos a b ha hb)

/-- The **execution** of a program on a triangular grid of `a` columns of `b` nodes. -/
abbrev TriRobotProgram.Execution (p : TriRobotProgram c K) (a b : ℕ) (ha : 3 ≤ a)
    (hb : 3 ≤ b) (φ : ℕ) : Type :=
  Common.Execution (triSystem a b φ (Fin c) p.robots) (p.toAlgorithm a b φ)

/-- A **run** of a program on a triangular grid (S1): a relaxed execution. -/
abbrev TriRobotProgram.Run (p : TriRobotProgram c K) (a b : ℕ) (ha : 3 ≤ a)
    (hb : 3 ≤ b) (φ : ℕ) : Type :=
  RelaxedExecution (triSystem a b φ (Fin c) p.robots) (p.toAlgorithm a b φ)

end MobilityMatters.Assemble.GraphRobots
