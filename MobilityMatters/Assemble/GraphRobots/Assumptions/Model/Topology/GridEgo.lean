module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Base
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start

@[expose] public section

/-!
# The robots on graphs: the topology `grid` with the egocentric view

The topology **grid** of the family `exploration-luminous` (`network = grid`), with the egocentric
view of [Nagahama2022Grid] §2, [Rauch2021Chirality] and [Bramas2026AsyncGrid]: a robot sees what
lies within `φ` of it, in a local frame (a symmetry of the square chosen by the adversary, a
rotation under a common chirality), and does not know the sides of the grid.  The frames, the view,
the system and the programs are in `Topology/GridEgo/Base.lean` (moved verbatim from
`Assemble/GridEgo.lean`, defect queue item 33); the instances are the grid's
(`Topology/Grid/Base.lean`).  This file is the **assembler of a variant from the meanings of its
assumptions** (stage 3 of the split of the graph-robot engine by assumption, 13 Nov 2026,
`ownscratch/assumption-split-3/`).

Besides the meanings, the assembler takes the reviewed boolean `perRobotLights` of the generator
(`GRID_EGO_VARIANTS`): whether the source's designated start fixes each robot's colour.  It is not
an assumption of the survey; when it is `false` the admissible programs give every robot the same
designated light.  The start's meaning decides whether the robots start with their designated
lights (`Engine.Start.Meaning.designatedLights`).

`Assemble/GraphRobots/SplitCheck.lean` proves that this assembler, at the parts the old engine reads
off the axes, is `Assemble.GridEgo.assemble` (`assemble_eq_gridEgo`).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.Assumptions
open MobilityMatters.Assemble.GridEgo

/-- The **meanings** a variant on the egocentric grid is assembled from. -/
structure Parts where
  /-- the scheduler (`Family/Scheduler/*`) -/
  scheduler : Family.Scheduler.Meaning
  /-- the memory (`Family/Memory/*`) -/
  memory : Family.Memory.Meaning
  /-- the visibility (`Family/Visibility/*`) -/
  visibility : Family.Visibility.Meaning
  /-- the chirality (`Family/Chirality/*`) -/
  chirality : Family.Chirality.Meaning
  /-- the exclusivity (`Engine/Exclusivity/*`) -/
  exclusivity : Engine.Exclusivity.Meaning
  /-- the faults (`Model/Faults/*`) -/
  faults : Model.Faults.Meaning
  /-- the crash budget `f` of the variant -/
  crashes : ℕ
  /-- the start policy (`Engine/Start/*`) -/
  start : Engine.Start.Meaning
  /-- the goal (`Family/Goal/<Family>/*`) -/
  goal : Family.Goal.Meaning
  /-- the **instance condition** of the variant's source, on the team size and the grid (engine
  finding GR4, hub task #375): `True` unless the generator's reviewed table states one (e.g.
  [Bramas2026AsyncGrid] §2 p.3: grids with at least `k` lines and `k` columns,
  `fun k w => k ≤ w.a ∧ k ≤ w.b`). -/
  fits : ℕ → GridRobotInstance → Prop := fun _ _ => True

/-- **Admissible**: the memory's meaning, and the designated start with one colour for all unless
the source's start fixes the colours (`perRobotLights`). -/
def Admissible (P : Parts) (perRobotLights : Bool) (alg : EgoAlgorithm) : Prop :=
  P.memory.admissible alg.colours alg.states ∧
    (perRobotLights = false → ∀ i, alg.program.startLights i = alg.program.initLight)

/-- **The start configuration** under the meaning of a start policy: the policy places the robots;
with designated lights every robot shows its designated light, otherwise `initLight`. -/
noncomputable def startConfig {c K : ℕ} (S : Engine.Start.Meaning) (p : EgoProgram c K)
    (w : GridRobotInstance) (φ : ℕ) :
    Configuration (egoSystem w.a w.b φ (Fin c) p.robots) (Fin K) :=
  fun i => ((S.pick (p.initPos w.a w.b w.ha w.hb) (w.start p.robots) i,
    cond S.designatedLights (p.startLights i) p.initLight), p.init)

/-- **The environment**: the four rotations under a common chirality, the exclusivity's clause, the
four clauses of the faults. -/
def env (P : Parts) {c K : ℕ} {p : EgoProgram c K} {a b φ : ℕ}
    (e : EgoProgram.Run p a b φ) : Prop :=
  (∀ t i, P.chirality.common → (e.adv t i).Oriented) ∧
    P.exclusivity.clause e ∧ P.faults.noFaults e ∧ P.faults.crash P.crashes e ∧
    P.faults.weak P.crashes e ∧ P.faults.strong P.crashes e

/-- **The task**: every run from the start of the start policy, with the visibility's range, that
the environment and the scheduler allow meets the goal. -/
def task (P : Parts) (alg : EgoAlgorithm) (w : GridRobotInstance) : Prop :=
  ∀ e : EgoProgram.Run alg.program w.a w.b P.visibility.range,
    e.conf 0 = startConfig P.start alg.program w P.visibility.range →
    env P e → P.scheduler.run e → P.goal.run P.crashes e

/-- **The model of a variant on the egocentric grid**, composed from the meanings of its
assumptions; `perRobotLights` from the generator's reviewed table. -/
noncomputable def assemble (axes : GraphRobotAxes) (goal : GraphRobotGoal) (perRobotLights : Bool)
    (P : Parts) : Model where
  assumptions := axesToAssumptions axes goal
  World := GridRobotInstance
  Algo := { alg : EgoAlgorithm // Admissible P perRobotLights alg }
  goal alg w := task P alg.1 w
  Solves alg w := task P alg.1 w
  team _ := 0
  size w := w.a * w.b
  edges w := w.a * (w.b - 1) + w.b * (w.a - 1)
  degree w := if w.a ≤ 2 ∧ w.b ≤ 2 then 2 else if w.a ≤ 2 ∨ w.b ≤ 2 then 3 else 4
  agents alg := alg.1.team
  colours alg := alg.1.colours
  bits alg _ := bits (S := Fin alg.1.states)
  time _ _ := 0
  admits alg w := P.fits alg.1.team w ∧ P.start.ok (w.start alg.1.team)

/-- The composed model carries the assumptions of the variant. -/
theorem assemble_assumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal) (p : Bool)
    (P : Parts) : (assemble axes goal p P).assumptions = axesToAssumptions axes goal := rfl

end MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo
