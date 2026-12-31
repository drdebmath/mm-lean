module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Lights
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Designated
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Terminating
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `grid_async_stop` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Grids, ASYNC, terminating, no chirality,
$\\varphi = 1$" of the family `exploration-luminous`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = none`,
`goal = terminating`, `memory = lights`, `network = grid`,
`scheduler = async`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_grid_async_stop : GraphRobotAxes where
  scheduler := .async
  memory := .both
  visibility := .phi1
  planeVisibility := .unlimited
  chirality := .none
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

/-- The **goal** of the variant "Grids, ASYNC, terminating, no chirality,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_grid_async_stop : GraphRobotGoal where
  family := .explorationLuminous
  goal := .terminating
  measure := .robotsAndColours

/-- The **meanings of the assumptions** of the variant "Grids, ASYNC,
terminating, no chirality, $\\varphi = 1$" of the family
`exploration-luminous`: one value file per assumption its topology reads (the
split of the engine by assumption, `scripts/graphrobot_assumption_files.json`,
13 Nov 2026). -/
def parts_grid_async_stop : Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.Async.meaning
  memory := Assemble.GraphRobots.Assumptions.Family.Memory.Lights.meaning
  visibility := Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.None.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.Designated.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Terminating.meaning

/-- The **model** of the variant "Grids, ASYNC, terminating, no chirality,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Nagahama2022Grid] and their Lean reading** (hub task
242, ruling of 22 Nov 2026; journal pages): Table 1 p. 75, §2 pp. 75-78, Thm 1
pp. 79-80, §4.3.6 pp. 96-98 (Algorithm 11, 6 robots, 3 colours, no chirality).

No common chirality: the eight symmetries of the square (p. 77),
`Chirality.None`; the frame is chosen per robot per activation (`adv t i`) as
the scheduler selects a view and a rule (§2.2.3 p. 78).

Source model [Nagahama2022Grid] (journal pp. 75-78 = PDF pp. 3-6): m × n grid,
unlabelled nodes, "Robots do not know m or n" (p. 76; GR3: compute reads a, b,
GridEgo/Base.lean l. 186; an upper row proved with a program that reads them
would hold for per-grid programs only, weaker than the source (the result rows
here are STATED ONLY); Thm 1's adversary works on each fixed grid); anonymous
identical deterministic robots, lights the only persistent memory (p. 76;
`Memory/Lights.meaning`, state s = 1; `memory := .both` in the axes is the
light-access value); φ = 1 (`visibility := .phi1`); M_{i,j} is the multiset of
colours on v_{i,j} (§2.2.1 p. 77): strong coloured multiplicity and towers
FAITHFUL (`exclusivity := .towers`; Algorithm 10 ends on the tower {G,W},
Algorithm 11 starts with {W,B}); "A solves P if there exists an initial
configuration C0 such that A solves P from C0" (p. 78) = designated start
FAITHFUL.

Scheduler (GR-async): `scheduler = async` admits exactly the fair round
(SSYNC) runs (`Assumptions/Family/Scheduler/Async.lean` l. 19, 27). The upper
rows use ASYNC algorithms, correct under SSYNC (§3 p. 79: executions in SSYNC
can happen in ASYNC); Thm 1 (p. 79) is an SSYNC theorem with a fair adversary:
it transfers exactly.

Goal: Definition 1 (p. 78), every node visited and a suffix with no robot
enabled, read as `Survey.ObliviousExploration.TerminatingGoal` = exploration ∧
∃ T, ∀ t ≥ T, c t = c T (`Survey/ObliviousExploration/Goal.lean` l. 306-307):
with lights only, FAITHFUL in effect.

Instances (GR4): every grid with a, b ≥ 1 is admitted (Grid/Base.lean l.
45-56); the source algorithms need larger grids (below); hub task 375 tabled
no instance condition for these variants (grid-async-stop-chirality: the
survey record's a ≥ 2, b ≥ 3 against the source's m, n ≥ 3 is the user's
survey-data decision), so thin grids stay admitted.

Own light (engine finding GR-self, hub task 242): the Compute input is the
internal state and the view (`Common/Round.lean` l. 110, 136); the egocentric
view gives the colour multiset per node and `origin` (GridEgo/Base.lean l.
144-151), not the robot's own colour, so two robots of a mixed tower with the
same frame get the same view and act alike. This holds under memory `.both` as
well (a common initial state, differing start lights). Algorithms 10 and 11
guard on the robot's own colour inside a mixed tower (Algorithm 10 p. 96: R2
own W on {G,W}, R3-R5 own G on {G,W}, R8 own B on {W,B}, R9 own W on {W,B}):
they are not Lean programs, so the upper rows are not implied by the source
algorithm in the Lean model (GR-self). Impossibility rows are unaffected (the
source robots are stronger).

Sanity (argued, not machine-checked): one robot that stays (1 colour, compute
= same light, stay) meets the goal on the 1 × 1 grid on every admitted run
(constant configuration, the only node occupied at time 0); the same program
on the 1 × 2 grid fails on the fully synchronous identity-frame run, which is
fair, fault-free and oriented (`admitsFSync`, Scheduler/Async.lean l. 27):
(0,1) is never occupied, so not every algorithm solves.

Rows: the result row (6 robots, 3 colours, §4.3.6) is FAITHFUL in statement
and STATED ONLY: the source needs m, n ≥ 3 (p. 96; the survey record's "a ≥ 2,
b ≥ 3" is a survey-data item for the user's batch) and the model admits thin
grids (GR4; no condition tabled, hub task 375); Algorithm 11 uses own colour
in mixed towers (GR-self). The agents lower bound 3 (Thm 1: "In case of φ = 1
and k = 2, no algorithm solves the terminating exploration of grids in the
SSYNC model … regardless of the number of colors and a common chirality",
proof on m, n ≥ 9) is FAITHFUL. Agents optimality "tight" is three against six
(no declaration; status a survey-data item for the user's batch). The open
question (close the gap 3..6, Conclusions p. 100) is text only. -/
-- The egocentric grid (`Assemble/GridEgo.lean`, defect queue item 33): the view
-- in local names through a frame of the square chosen by the adversary. The
-- designated start gives each robot its initial light (Nagahama2022Grid: "each
-- algorithm lists its 'Initial configuration', e.g. Algorithm 1: {(v0,0, {G}),
-- (v0,1, {W})}").
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ); it is the model
-- `Assemble.GridEgo.assemble axes_grid_async_stop goal_grid_async_stop true` of
-- the old engine (`Assemble/GraphRobots/SplitCheckVariants.lean`).
noncomputable def model_grid_async_stop : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.assemble
    axes_grid_async_stop goal_grid_async_stop true parts_grid_async_stop

end MobilityMatters.Survey.ExplorationLuminous.Models
