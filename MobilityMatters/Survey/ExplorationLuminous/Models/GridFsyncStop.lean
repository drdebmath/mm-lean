module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousGrid
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStop
public import MobilityMatters.Assemble.LuminousGrid.GridFsyncStop

@[expose] public section

/-!
# The model of the variant `grid_fsync_stop` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Grids, FSYNC, terminating, no chirality,
$\\varphi = 1$" of the family `exploration-luminous`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = none`,
`goal = terminating`, `memory = lights`, `network = grid`,
`scheduler = fsync`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_grid_fsync_stop : GraphRobotAxes where
  scheduler := .fsync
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

/-- The **goal** of the variant "Grids, FSYNC, terminating, no chirality,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_grid_fsync_stop : GraphRobotGoal where
  family := .explorationLuminous
  goal := .terminating
  measure := .robotsAndColours

/-- The **model** of the variant "Grids, FSYNC, terminating, no chirality,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Nagahama2022Grid] and [Bramas2023Chirality] and their
Lean reading** (hub task 245, ruling of 22 Nov 2026; journal pages): Nagahama
Table 1 p. 75, §2 pp. 76-78, §4.2.6 p. 85 (4 robots, 3 colours), §4.2.8 p. 88
(5 robots, 2 colours); Bramas Thm 1 p. 15.

Engine: the paper's grid model, not GridEgo (`Assemble/LuminousGrid.lean`):
instances `GridWorld` = {(m, n) | (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)} (l. 246);
the source assumes m ≥ 2, n ≥ 3 (§4.2.5-4.2.8, pp. 84-88); the m × 2 grids are
the quarter-turns of the admitted 2 × m grids, and the class is closed under
that turn because the rule reads only frame-free views (argued, not
machine-checked). GR3 and GR4 do not apply.

Robots: anonymous, deterministic, a light of `colours` colours and no other
memory (p. 76); `rule : GView colours → Fin colours × Move` (l. 142) does not
read m, n ("Robots do not know m or n", p. 76); `start : ∀ m n` (l. 143) is
the per-grid designated start, = "A solves P if there exists an initial
configuration C0" (§2.3, p. 78). Towers and swaps allowed, colour counts per
node (multisets, p. 77). Own colour in the view (`GView.own`, l. 102; V =
(c_r, M...), p. 77): GR-self does not apply.

Synchrony FSYNC: every robot every round (`stepG`, l. 148); no faults, static
grid. The axes record (`memory := .both`, l. 31 of the model file) is not read
by the paper assembler.

Goal: the assembler's own predicate, not the family goal
`Survey/ExplorationLuminous/Goal.lean` (whose text, quoted above, is
[Ooshita2022Ring]'s): under every admissible scheduler ∃ T, the configuration
is constant from T and every node is visited by T. Definition 1 (p. 78): every
node visited and a suffix with no robot enabled. Equivalent because a Lean
move into a wall is a stay whose wall-ness is fixed by the canonical view, so
such rules translate to no-ops (argued, not machine-checked).

View φ = 1, no chirality: own colour and the colour counts of the own node and
the four neighbours, wall = ⊥ (p. 77); the scheduler picks a frame among the 8
symmetries realising the canonical view (`AdmissibleG`, l. 167) = the source's
choice of view and rule when several match (§2.2.2-2.2.3, pp. 77-78) (argued,
not machine-checked). Goal `SolvesGrid` (l. 186).

Rows: §4.2.6 (4 robots, 3 colours) and §4.2.8 (5 robots, 2 colours) FAITHFUL
and PROVED with the library's algorithms (3 robots with 3 resp. 2 colours, not
the source's). Agents ≥ 2 (Bramas Thm 1, perpetual, transferred by Nagahama p.
75) FAITHFUL, PROVED with its own adversary
(`GridOpen.lb_Bramas2023Chirality_grid_fsync_stop_0`). Open question restated
'three or four' (`OPEN_STATED`, hub task 245) and answered: three
(`Theorems/GridTwoRobotsTheorem.lean` l. 34 `agentComplexity_three_grid`,
library, `proof/grid-two-robots.md` ).

Sanity: S1 machine-checked, `LuminousGrid.threeAlgo_solves`
(`Assemble/LuminousGrid.lean` l. 463). S2 machine-checked: one robot fails on
2 × 3, `GridTwoRobotsGlobal.one_robot_fails`
(`Theorems/GridTwoRobotsGlobal.lean` l. 740), used by `GridOpen.two_le_agents`
(`Survey/ExplorationLuminous/GridOpen.lean` l. 41). -/
-- This variant is assembled on the general grid model of the paper
-- (`Assemble/LuminousGrid.lean`): every team, every number of colours, every
-- rule table on the canonical views; the graph-robots model tells a robot the
-- size of the grid.
noncomputable def model_grid_fsync_stop : Model :=
  Assemble.LuminousGrid.assemble

end MobilityMatters.Survey.ExplorationLuminous.Models
