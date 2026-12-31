module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Triangular
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.FSync
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Lights
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Designated
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency.PerRobot
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `triangular_fsync_perpetual` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Triangular grids, FSYNC, perpetual, no
chirality, $\\varphi = 1$" of the family `exploration-luminous`, as the survey
records them: `direction = undirected`, `dynamics = static`, `faults = none`,
`goal = perpetual`, `memory = lights`, `network = triangular`,
`scheduler = fsync`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_triangular_fsync_perpetual : GraphRobotAxes where
  scheduler := .fsync
  memory := .both
  visibility := .phi1
  planeVisibility := .unlimited
  chirality := .none
  frames := .none
  goal := .perpetual
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  multiplicity := .strong
  exclusivity := .towers
  dynamics := .static
  direction := .undirected
  body := .point
  opacity := .transparent
  movement := .nonRigid
  topology := .triangular
  crashes := 0
  start := .designated
  faultsConsistent := by decide
  -- Reviewed on 12 Nov 2026 (the table GRAPHROBOT_FRAME_CONSISTENCY): the survey records "each
  -- robot keeps the same chirality in every round (robots need not agree on it)" for the
  -- result of the variant; [Das2025Triangular] §2: "In this work, the robots are fully
  -- disoriented. We have given an algorithm where the robots have consistent chirality i.e.
  -- the clockwise sense remains the same in each round."
  frameConsistency := .perRobot

/-- The **goal** of the variant "Triangular grids, FSYNC, perpetual, no
chirality, $\\varphi = 1$" of the family `exploration-luminous`: the robots
explore the graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_triangular_fsync_perpetual : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **meanings of the assumptions** of the variant "Triangular grids,
FSYNC, perpetual, no chirality, $\\varphi = 1$" of the family
`exploration-luminous`: one value file per assumption its topology reads (the
split of the engine by assumption, `scripts/graphrobot_assumption_files.json`,
13 Nov 2026). -/
def parts_triangular_fsync_perpetual : Assemble.GraphRobots.Assumptions.Model.Topology.Triangular.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.FSync.meaning
  memory := Assemble.GraphRobots.Assumptions.Family.Memory.Lights.meaning
  visibility := Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.None.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.Designated.meaning
  frameConsistency := Assemble.GraphRobots.Assumptions.Engine.FrameConsistency.PerRobot.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual.meaning

/-- The **model** of the variant "Triangular grids, FSYNC, perpetual, no
chirality, $\\varphi = 1$" of the family `exploration-luminous`: the robots
explore the graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
-/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ); it is the model
-- `assemble axes_triangular_fsync_perpetual goal_triangular_fsync_perpetual` of
-- the old engine (`Assemble/GraphRobots/SplitCheckVariants.lean`).
noncomputable def model_triangular_fsync_perpetual : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.Triangular.assemble
    axes_triangular_fsync_perpetual goal_triangular_fsync_perpetual parts_triangular_fsync_perpetual

end MobilityMatters.Survey.ExplorationLuminous.Models
