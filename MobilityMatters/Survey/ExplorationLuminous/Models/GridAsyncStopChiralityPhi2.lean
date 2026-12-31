module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Lights
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi2
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.Common
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Designated
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Terminating
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `grid_async_stop_chirality_phi2` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Grids, ASYNC, terminating, chirality,
$\\varphi = 2$" of the family `exploration-luminous`, as the survey records
them: `chirality = common`, `direction = undirected`, `dynamics = static`,
`faults = none`, `goal = terminating`, `memory = lights`, `network = grid`,
`scheduler = async`, `visibility = phi-2`. The axes the variant does not
record are the defaults of the family. The **crash budget** of the variant is
`f = 0`: the number of robots that may crash is a parameter of the variant and
not of the instance. The **start policy** is `designated` (S5). -/
def axes_grid_async_stop_chirality_phi2 : GraphRobotAxes where
  scheduler := .async
  memory := .both
  visibility := .phi2
  planeVisibility := .unlimited
  chirality := .common
  frames := .none
  goal := .terminating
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
  topology := .grid
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Grids, ASYNC, terminating, chirality,
$\\varphi = 2$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_grid_async_stop_chirality_phi2 : GraphRobotGoal where
  family := .explorationLuminous
  goal := .terminating
  measure := .robotsAndColours

/-- The **meanings of the assumptions** of the variant "Grids, ASYNC,
terminating, chirality, $\\varphi = 2$" of the family `exploration-luminous`:
one value file per assumption its topology reads (the split of the engine by
assumption, `scripts/graphrobot_assumption_files.json`, 13 Nov 2026). -/
def parts_grid_async_stop_chirality_phi2 : Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.Async.meaning
  memory := Assemble.GraphRobots.Assumptions.Family.Memory.Lights.meaning
  visibility := Assemble.GraphRobots.Assumptions.Family.Visibility.Phi2.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.Common.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.Designated.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Terminating.meaning
  fits := fun _ w => (2 ≤ w.a ∧ 3 ≤ w.b) ∨ (3 ≤ w.a ∧ 2 ≤ w.b)

/-- The **model** of the variant "Grids, ASYNC, terminating, chirality,
$\\varphi = 2$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Nagahama2022Grid] and [Bramas2023Chirality] and their
Lean reading** (hub task 243, ruling of 22 Nov 2026; PDF pages): Nagahama
Table 1 p. 3, §2 pp. 4-6, §4.3.1 p. 16 (Algorithm 6, 2 robots, 3 colours),
§4.3.3 p. 19 (Algorithm 8, 3 robots, 2 colours); Bramas Thms 1-2 pp. 16-18.

Visibility 2 (`visibility := .phi2`), common chirality (the four rotations),
terminating, lights, designated start.

Source model [Nagahama2022Grid] (PDF p. 4-6): anonymous identical robots,
lights the only persistent memory, "Robots do not know m or n" (p. 4; GR3),
configurations map nodes to multisets of colours (§2.2.1, p. 5): towers and
strong multiplicity are FAITHFUL (`exclusivity := .towers`); transparent views
within φ FAITHFUL; "A solves P if there exists an initial configuration C0
such that A solves P from C0" (p. 6) = designated start FAITHFUL.

Scheduler (GR-async): `scheduler = async` admits exactly the fair round
(SSYNC) runs (`Assumptions/Family/Scheduler/Async.lean` l. 19, 27); Nagahama's
algorithms are ASYNC, and an ASYNC algorithm works under fair SSYNC (p. 16:
"robots can achieve terminating exploration with those algorithms also in the
SSYNC and FSYNC models"), so the upper rows ask no more than the source on the
scheduler.

Grid sides (GR3): compute reads a, b (GridEgo/Base.lean l. 186); the result
rows of grid-async-stop-phi2 are proved with per-grid rules
(`Rows/GridAsyncStopPhi2.lean` `stitchStop`: the compute phase picks the
grid's rule), so they hold for per-grid programs, weaker than the source's
robots, which "do not know m or n" (p. 4). Instances (GR4, hub task 375): the
model asks the source's m ≥ 2, n ≥ 3 in both orientations (§4.3.1-4.3.4,
ruling #243: `fits := fun _ w => (2 ≤ w.a ∧ 3 ≤ w.b) ∨ (3 ≤ w.a ∧ 2 ≤ w.b)` ),
so the result rows are not asked on thin grids.

Goal (G1): the model reads
`Survey.ObliviousExploration.TerminatingGoal e.conf`
(`Assumptions/Family/Goal/ExplorationLuminous/Terminating.lean` l. 19) =
exploration ∧ ∃ T, ∀ t ≥ T, c t = c T (`Survey/ObliviousExploration/Goal.lean`
l. 306), not `Survey.ExplorationLuminous.TerminatingGoal c Stop`
(`Survey/ExplorationLuminous/Goal.lean` l. 176). With lights only, in a fair
round run "eventually constant" is "eventually no robot is enabled",
Nagahama's Definition 1 (p. 6; actions change colour or position, C_{j-1} ≠
C_j): FAITHFUL in effect. The generic goal docstring ("either stop for good or
keep exploring it for ever") refers to the family; this variant uses the
terminating goal.

Correctness of Nagahama's algorithms is by rule sets and figures (Algorithms
6-9), with no formal proof.

Memory axis: `memory := .both` in the axes is the light-access value (the
robot reads and sets its light); the parts read `Memory/Lights.meaning`, whose
internal state is trivial (s = 1), so the robots have no memory besides the
light.

Own light (engine finding GR-self, hub task 242): the GridEgo view gives the
colours on each node but no separate own colour. Whether Algorithms 6-9 guard
on the robot's own colour inside a tower of two colours was not checked in
this audit; an upper row is implied by the source only if they do not.

Lower bound (agents ≥ 2): [Bramas2023Chirality] Thm 1 (p. 16, FSYNC,
perpetual): "The PFGE problem is not solvable with only one robot, for any
finite visibility range"; it transfers (ASYNC admits FSYNC runs; the one-robot
adversary defeats a per-grid program; the terminating version is proved for
the FSYNC siblings in `Survey/ExplorationLuminous/GridStopOneRobot.lean`,
whose adversary run is a fair round run). FAITHFUL.

Sanity (argued, not machine-checked): on the 1 × 1 grid one robot that stays
meets the goal on every admitted run; the same robot on the 1 × 2 grid never
visits (0,1); a robot that always moves on 1 × 2 explores but never
terminates, so the goal really asks for termination.

Lower bound (colours ≥ 2 for two robots): [Bramas2023Chirality] Thm 2 (p. 18):
"not solvable with two robots and only one color, for any finite visibility
range"; it holds without exclusiveness (p. 8) and opacity hides nothing for
two robots. The transfer to terminating exploration is Nagahama's one-sentence
remark (p. 3); Thm 2's proof uses Lemmas 1 and 3 (pp. 15-17), which are
perpetual-specific: transfer UNVERIFIED, the row stays STATED ONLY with that
caveat.

Optimality: agents 2 = Algorithm 6 with Thm 1 (FAITHFUL); colours two against
three for two robots, exact number open (no declaration). -/
-- The egocentric grid (`Assemble/GridEgo.lean`, defect queue item 33): the view
-- in local names through a frame of the square chosen by the adversary. The
-- designated start gives each robot its initial light (Nagahama2022Grid: "each
-- algorithm lists its 'Initial configuration', e.g. Algorithm 1: {(v0,0, {G}),
-- (v0,1, {W})}").
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ); it is the model
-- `Assemble.GridEgo.assemble axes_grid_async_stop_chirality_phi2 goal_grid_async_stop_chirality_phi2 true`
-- of the old engine (`Assemble/GraphRobots/SplitCheckVariants.lean`).
noncomputable def model_grid_async_stop_chirality_phi2 : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.assemble
    axes_grid_async_stop_chirality_phi2 goal_grid_async_stop_chirality_phi2 true parts_grid_async_stop_chirality_phi2

end MobilityMatters.Survey.ExplorationLuminous.Models
