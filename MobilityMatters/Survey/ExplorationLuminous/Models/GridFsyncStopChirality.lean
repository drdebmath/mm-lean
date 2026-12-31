module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousGridVariants
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStopChirality
public import MobilityMatters.Assemble.LuminousGridVariants.GridFsyncStopChirality

@[expose] public section

/-!
# The model of the variant `grid_fsync_stop_chirality` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Grids, FSYNC, terminating, chirality,
$\\varphi = 1$" of the family `exploration-luminous`, as the survey records
them: `chirality = common`, `direction = undirected`, `dynamics = static`,
`faults = none`, `goal = terminating`, `memory = lights`, `network = grid`,
`scheduler = fsync`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_grid_fsync_stop_chirality : GraphRobotAxes where
  scheduler := .fsync
  memory := .both
  visibility := .phi1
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

/-- The **goal** of the variant "Grids, FSYNC, terminating, chirality,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_grid_fsync_stop_chirality : GraphRobotGoal where
  family := .explorationLuminous
  goal := .terminating
  measure := .robotsAndColours

/-- The **model** of the variant "Grids, FSYNC, terminating, chirality,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Nagahama2022Grid] and [Bramas2023Chirality] and their
Lean reading** (hub task 245, ruling of 22 Nov 2026; journal pages): Nagahama
Table 1 p. 75, §2 pp. 76-78, §4.2.5 p. 84 (2 robots, 3 colours), §4.2.7 p. 86
(3 robots, 2 colours); Bramas Thm 1 p. 15, Thm 3 p. 19.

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

View φ = 1, common chirality: as without chirality, but canonicalised over the
4 rotations, and the scheduler picks a rotation realising the view
(`AdmissibleC`, `Assemble/LuminousGridVariants.lean` l. 292; `stepC` l. 281;
goal `SolvesC` l. 303) = the source's four views (p. 77-78) (argued, not
machine-checked).

Rows: §4.2.5 and §4.2.7 FAITHFUL and PROVED (`GridTwoChiralityRows`,
`GeneratedGrid.result_chirality` ). Agents ≥ 2 and agent optimality 2 FAITHFUL
and PROVED (`GridStopOneRobot.Chirality`, own 4 × 4 adversary). Colours ≥ 3
for two robots ([Bramas2023Chirality] Theorem 3 p. 19, via Table 1 of
[Nagahama2022Grid] p. 75) is FAITHFUL to the survey and refuted in the Lean
model (`GridTwoColourFixedRows.not_lb_colours_stop_chirality`,
machine-checked: two robots, two colours, one fixed corner start); colour
optimality 3 is refuted with it (`not_optimal_colours_stop_chirality`). A
possible reason, not proved: Theorem 3's proof uses Lemma 1 (p. 14), stated
for perpetual exploration.

Sanity: S1 machine-checked, `LuminousGridVariants.twoAlgoC_solves`
(`Assemble/LuminousGridVariants.lean` l. 382). S2 machine-checked: one robot
fails on 4 × 4, `GridStopOneRobot.Chirality.one_robot_not_stop_C`
(`Survey/ExplorationLuminous/GridStopOneRobot.lean` l. 103). -/
-- This variant is assembled on the general grid model of the paper
-- (`Assemble/LuminousGrid.lean`): every team, every number of colours, every
-- rule table on the canonical views; the graph-robots model tells a robot the
-- size of the grid.
noncomputable def model_grid_fsync_stop_chirality : Model :=
  Assemble.LuminousGridVariants.assembleChirality

end MobilityMatters.Survey.ExplorationLuminous.Models
