module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousGridVariants
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStopPhi2
public import MobilityMatters.Assemble.LuminousGridVariants.GridFsyncStopPhi2

@[expose] public section

/-!
# The model of the variant `grid_fsync_stop_phi2` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Grids, FSYNC, terminating, no chirality,
$\\varphi = 2$" of the family `exploration-luminous`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = none`,
`goal = terminating`, `memory = lights`, `network = grid`,
`scheduler = fsync`, `visibility = phi-2`. The axes the variant does not
record are the defaults of the family. The **crash budget** of the variant is
`f = 0`: the number of robots that may crash is a parameter of the variant and
not of the instance. The **start policy** is `designated` (S5). -/
def axes_grid_fsync_stop_phi2 : GraphRobotAxes where
  scheduler := .fsync
  memory := .both
  visibility := .phi2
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

/-- The **goal** of the variant "Grids, FSYNC, terminating, no chirality,
$\\varphi = 2$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_grid_fsync_stop_phi2 : GraphRobotGoal where
  family := .explorationLuminous
  goal := .terminating
  measure := .robotsAndColours

/-- The **model** of the variant "Grids, FSYNC, terminating, no chirality,
$\\varphi = 2$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Nagahama2022Grid] and [Bramas2023Chirality] and their
Lean reading** (hub task 246, ruling of 22 Nov 2026; PDF pages): Nagahama
Table 1 p. 3, §2 pp. 4-6, §4.2.2 p. 11 (Algorithm 2, 3 robots, 2 colours, no
chirality), §4.2.4 p. 12 (4 robots, 1 colour); Bramas Thm 1 p. 16.

Engine `Assemble.LuminousGridVariants.assemblePhi2` (not GridEgo): instances
`GridWorld` = {(m, n) | (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)}
(`LuminousGrid.lean` l. 246) = the source's m ≥ 2, n ≥ 3 in both orientations
FAITHFUL (no GR4); algorithms `GridAlgo2`: rule : GView2 colours → Fin colours
× Move, reading the own colour (own field: no GR-self), the own node's colour
counts and the canonical φ = 2 view over the 12 offsets within 2 hops with
walls outside; the rule does not read m, n (no GR3); lights the only memory
FAITHFUL; designated start, towers and colour counts (strong multiplicity)
FAITHFUL.

No chirality: the view is canonicalised over the 8 symmetries and the
scheduler picks a frame realising it (`Admissible2G`) = Nagahama's "one
combination of a view and a rule is selected by the scheduler" FAITHFUL; every
algorithm has an admissible scheduler (`canonSched2_admissible`). FSYNC
(`step2G`, every robot every round) FAITHFUL. Goal (G1) `Solves2G`: ∃ T, the
run is constant from T and every node is visited by T: Definition 1 (p. 6)
FAITHFUL in effect.

Rows: §4.2.2 (3 robots, 2 colours) PROVED
(`Assemble/LuminousGridVariants/GridFsyncStopPhi2.lean` l. 41) with
`twoAlgo2`, the library's three-robot two-colour φ = 1 algorithm (reading only
the φ = 1 part of the view), not Nagahama's Algorithm 2: an existential row,
so faithful. §4.2.4 (4 robots, 1 colour) FAITHFUL, STATED ONLY; the source's
construction is informal (Algorithm 2 with W replaced by two G's, p. 12) and
needs towers and counts, which the model has. Bramas Thm 1 (common chirality)
holds a fortiori without chirality: PROVED (`GridStopOneRobot.lean` l. 283,
met l. 291).

Optimality: agents two against three, exact number open; no colour lower bound
for three robots (no declarations). Bramas Thm 2 holds a fortiori (two robots
need two colours) and Table 1 gives 3 robots for one colour; not survey rows
here.

Sanity: S1 is machine-checked (`twoAlgo2_solves`, e.g. on 4 × 3). S2 is
argued, not machine-checked: one robot of one colour with rule (0, stay) on 2
× 3 keeps a constant run that visits only (0,0), and `canonSched2` is
admissible, so `Solves2G` fails. -/
-- This variant is assembled on the general grid model of the paper
-- (`Assemble/LuminousGrid.lean`): every team, every number of colours, every
-- rule table on the canonical views; the graph-robots model tells a robot the
-- size of the grid.
noncomputable def model_grid_fsync_stop_phi2 : Model :=
  Assemble.LuminousGridVariants.assemblePhi2

end MobilityMatters.Survey.ExplorationLuminous.Models
