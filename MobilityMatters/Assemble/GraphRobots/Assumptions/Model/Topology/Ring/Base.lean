module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Graphs.Robots

@[expose] public section

/-!
# The robots on graphs: the topology `ring` (φ-hop view): the instances, the programs and the system

The declarations of the topology that the old engine (`Assemble/GraphRobots/Ring.lean`) shares with
the composed models, moved verbatim from it on 13 Nov 2026 (full names unchanged).  The
assembler of the topology, from the meanings of the assumptions, is `Topology/Ring.lean`; keeping
it in its own file means that a change of the assembler rebuilds the variants on this topology
only, and not the old engine.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open AtlasAxis

/-- The **ring** of `n` nodes: the cycle graph of `Graphs/Robots.lean`. -/
abbrev RobotRing (n : ℕ) : SimpleGraph (Fin n) := Graphs.RingGraph n

/-- The adjacency of the cycle graph is decidable: two nodes are adjacent when
they are one step apart on the ring. -/
instance (n : ℕ) : DecidableRel (SimpleGraph.cycleGraph n).Adj :=
  fun _ _ => decidable_of_iff _ SimpleGraph.cycleGraph_adj'.symm

/-- An **instance** of the two exploration families: a ring of `n` nodes, and the
**placement** the adversary chooses for a team of every size.

The instance says **nothing** about the team of robots: the number of robots
that walk on the ring is a *measure of the algorithm* (`Model.agents`), so the
placement is given for every team (`start k`), and the task reads the one of the
team of the algorithm.  Whether the execution starts from the adversary's
placement or from the program's (`GraphRobotProgram.initPos`) is the **start
policy** of the variant (`GraphRobotAxes.start`, S5).

This is what makes the model of the family a model of the survey's claims: the
survey's claims are about an algorithm with `k` robots that works on *every*
ring, and a model in which the instance fixed the team would refute every one
of them for the shape of the model alone
(`assemble_has_an_instance_at_every_admissible_size`). -/
structure GraphRobotInstance where
  /-- the number of nodes of the ring -/
  n : ℕ
  /-- the ring has at least two nodes -/
  hn : 2 ≤ n
  /-- the **placement** the adversary chooses: the node every robot of a team of
  `k` robots starts on (read when the start policy is not `designated`) -/
  start : ∀ (k : ℕ), Fin k → Fin n

/-- A **program** of the robots on a ring, with `c` colours and `K` states: the
Look–Compute–Move program every robot runs, for every number of nodes, as the
survey's algorithms are uniform (they know neither `n` nor `k`).

* `robots` is the number of robots the program uses -- the measure `k`, which
  is a measure of the *algorithm* and not of the instance;
* `initPos` is the **initial configuration** the program prescribes: the node
  every robot starts on, on a ring of `n` nodes.  It is used only when the
  variant **designates** the start (`StartPolicy.designated`), as the myopic
  luminous algorithms do; otherwise the adversary's placement of the instance
  is used (S5);
* the light of a robot is a colour of `Fin c` -- the measure `c` is the number
  of colours of the light ([Das2016Lights], §1);
* the internal state of a robot is one of `K` states -- the *persistent
  memory* of the robot; the number of bits it uses is `⌈log₂ K⌉`
  (`Common.bits`);
* `compute` is the *Compute* phase: the new state, the new colour and the
  action, from the state and the φ-hop view;
* `stopped` says which states are those of a robot that has stopped for good,
  and `staysWhenStopped` says that such a robot does not move and does not
  change its state any more. -/
structure GraphRobotProgram (c K : ℕ) where
  /-- the number of robots the program uses -- the measure `k` -/
  robots : ℕ
  /-- the **initial configuration** the program prescribes: the node every
  robot starts on, on a ring of `n` nodes.

  The hypothesis `2 ≤ n` says that the ring is not degenerate; it is what the
  instances of the family satisfy.  (A placement for *every* `n`, the one the
  rings of `n = 0` nodes would ask for, cannot be given: there is no node of
  such a ring.) -/
  initPos : ∀ (n : ℕ), 2 ≤ n → Fin robots → Fin n
  /-- the internal state before the first round -/
  init : Fin K
  /-- the colour a robot shows before its first Compute -/
  initLight : Fin c
  /-- the *Compute* phase -/
  compute : ∀ (n : ℕ), Fin K → Graphs.HopView (Fin n) (Fin c) →
    Fin K × Fin c × Graphs.RobotAct (Fin n)
  /-- the states of a robot that has stopped for good -/
  stopped : Fin K → Prop
  /-- a stopped robot does not move and keeps its state -/
  staysWhenStopped : ∀ (n : ℕ) (s : Fin K) (v : Graphs.HopView (Fin n) (Fin c)),
    stopped s → (compute n s v).1 = s ∧ (compute n s v).2.2 = .stay

/-- An **algorithm** of the two exploration families: a program, with the number
of colours and the number of states it uses. -/
structure GraphRobotAlgorithm where
  /-- the number of colours of the light -/
  colours : ℕ
  /-- the number of states of a robot -/
  states : ℕ
  /-- the program -/
  program : GraphRobotProgram colours states

/-- The **team** of an algorithm: the number of robots it uses.  This is the
measure `k` of the survey, and it is a measure of the *algorithm*: no instance
of the family fixes it (`GraphRobotInstance`). -/
def GraphRobotAlgorithm.team (alg : GraphRobotAlgorithm) : ℕ := alg.program.robots

/-- The **system** of the robots on a ring of `n` nodes: the φ-hop view, the
frames of the adversary and the moves of `Graphs/Robots.lean`. -/
def graphSystem (n : ℕ) (hn : 2 ≤ n) (φ : ℕ) (C : Type*) (k : ℕ) : System (Fin k) :=
  Graphs.robotSystem (RobotRing n) (Graphs.ringDist_isHopDistance n hn) φ C (Fin k)

/-- The **algorithm** a program gives on a ring of `n` nodes.  The team of the
execution is the team of the program: the program runs with exactly the
`robots` robots it declares. -/
def GraphRobotProgram.toAlgorithm (p : GraphRobotProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) : Algorithm (graphSystem n hn φ (Fin c) p.robots) (Fin K) where
  init := p.init
  initLight := p.initLight
  compute := fun s v => p.compute n s v

/-- The **initial configuration** a program prescribes on a ring of `n` nodes:
every robot stands on the node the program gives it, with the initial colour
and the initial state of the program. -/
def GraphRobotProgram.initialConfig (p : GraphRobotProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) : Configuration (graphSystem n hn φ (Fin c) p.robots) (Fin K) :=
  initialConfiguration (graphSystem n hn φ (Fin c) p.robots) (p.toAlgorithm n hn φ)
    (p.initPos n hn)

/-- The **execution** of a program on a ring of `n` nodes.  The team of the
execution is the team of the program: `p.robots` robots. -/
abbrev GraphRobotProgram.Execution (p : GraphRobotProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) : Type :=
  Common.Execution (graphSystem n hn φ (Fin c) p.robots) (p.toAlgorithm n hn φ)

/-- A **run** of a program on a ring of `n` nodes (S1): a relaxed execution, in
which only the robots that are not faulty must follow the algorithm; the fault
model of the variant (`graphEnv`) says which robots may deviate and how. -/
abbrev GraphRobotProgram.Run (p : GraphRobotProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) : Type :=
  RelaxedExecution (graphSystem n hn φ (Fin c) p.robots) (p.toAlgorithm n hn φ)

end MobilityMatters.Assemble.GraphRobots
