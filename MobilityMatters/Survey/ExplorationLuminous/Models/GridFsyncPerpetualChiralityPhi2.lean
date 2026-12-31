module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousGridPerpetual
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncPerpetualChiralityPhi2
public import MobilityMatters.Assemble.LuminousGridPerpetual.GridFsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# The model of the variant `grid_fsync_perpetual_chirality_phi2` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Grids, FSYNC, perpetual, chirality, $\\varphi
= 2$" of the family `exploration-luminous`, as the survey records them:
`chirality = common`, `direction = undirected`, `dynamics = static`,
`faults = none`, `goal = perpetual`, `memory = lights`, `network = grid`,
`scheduler = fsync`, `visibility = phi-2`. The axes the variant does not
record are the defaults of the family. The **crash budget** of the variant is
`f = 0`: the number of robots that may crash is a parameter of the variant and
not of the instance. The **start policy** is `designated` (S5). -/
def axes_grid_fsync_perpetual_chirality_phi2 : GraphRobotAxes where
  scheduler := .fsync
  memory := .both
  visibility := .phi2
  planeVisibility := .unlimited
  chirality := .common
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
  topology := .grid
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Grids, FSYNC, perpetual, chirality, $\\varphi
= 2$" of the family `exploration-luminous`: the robots explore the grid
perpetually: every node is occupied infinitely often in every FSYNC execution
from the algorithm's start, with visibility two and common chirality
([Bramas2023Chirality], §2.4, pp. 11-12). -/
def goal_grid_fsync_perpetual_chirality_phi2 : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **model** of the variant "Grids, FSYNC, perpetual, chirality,
$\\varphi = 2$" of the family `exploration-luminous`: the robots explore the
grid perpetually: every node is occupied infinitely often in every FSYNC
execution from the algorithm's start, with visibility two and common chirality
([Bramas2023Chirality], §2.4, pp. 11-12).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Bramas2023Chirality] and their Lean reading** (hub task
244, ruling of 22 Nov 2026; printed pages of TCS 977 (2023) 114162): §2 pp.
8-14, Thm 1 p. 15, Thm 2 p. 17, Thm 6 p. 35, Thm 7 p. 38.

Visibility 2 (`visibility := .phi2`): the twelve nodes at distance at most 2
(`copy2`, `offs` ).

Grid: "a finite grid made of L ≥ n lines and C ≥ n columns" (§2 p. 8): every m
× n grid with m, n ≥ 1 (`PGridWorld`), and an algorithm of k robots admits the
grids whose two sides are at least k (`admits`). The rule reads only the view:
a robot knows neither the size of the grid nor coordinates (the paper's
coordinates are "for the analysis only"). FAITHFUL.

Agents: anonymous robots whose only memory is a light (§2 p. 9): `GridAlgo` /
`GridAlgoR2`, `rule : view → Fin colours × Move`, no other memory; the axes
record above (`memory := .both`, `exclusivity`, `opacity` ) is not read by
this model (`assemblePerpChirality`, `assemblePerpChiralityPhi2` ); the survey
records `memory = lights`. Measures: `agents` is the number of robots n,
`colours` is |Cl|. FAITHFUL.

Synchrony, view and chirality: FSYNC rounds (§2 p. 9; `stepC`, `stepR2` ), no
time measure read. Common chirality with self-inconsistent robots, "the
rotations of angle 0, π/2, π and 3π/2" (§2.2 p. 10): the rule reads the
canonical view (the least rotated copy) and the scheduler picks per robot and
round a rotation realising it (`AdmissibleC`, `AdmissibleR2` ); every Lean run
is a paper run of the rule turned back, so impossibilities transfer and the
paper's algorithms are in the class. No faults; the lights are the only
communication. FAITHFUL.

Goal: "for every node u ∈ V and for every time t, there exists a time t′ ≥ t
such that u is occupied", for every grid with at least n lines and n columns
and every initial configuration (§2.4 pp. 11-12): `PerpC` / `PerpR2` (the
start is on the grid, and every node is occupied infinitely often under every
admissible scheduler). FAITHFUL. The family goal file `Goal.lean` is not read
by this model.

D-start (declared deviation): Init(G) is a non-empty set of initial
configurations (§2.3 p. 11) and the algorithms use locally-defined sets (§2.7
pp. 13-14); the Lean algorithm designates one start per grid (`start`,
`StartOnGrid` ). The upper rows are weaker than the survey's "locally defined
initial configurations"; the impossibility rows are exact (Lemma 1 p. 14
reduces Init to one configuration).

D-towers (declared deviation; engine finding GR-excl, #121, task 154): "We
forbid any two robots to occupy the same node simultaneously" (§2 p. 9), and
swaps are excluded in the algorithms but not assumed by the impossibility
results (p. 9); the Lean model allows towers (`exclusivity := .towers`;
`moveG` has no collision check) and does not model edge swaps. The
impossibility rows are stronger than the paper's; the upper rows do not assert
exclusiveness (the runs of Vone32, Vtwo13 and twoColAlgo are tower- and
swap-free by simulation, not in Lean).

D-opaque (declared deviation, harmless): "robots are opaque" (§2 p. 9); the
Lean view is transparent (`opacity := .transparent`). Nothing changes at φ =
1; at φ = 2 transparency gives more information, so the upper rows are weaker,
and the two-robot lower bounds are unaffected ("a wall is never hidden", p.
13).

Sanity (machine-checked in scratch, not in the library:
`ownscratch/lane1/T244Sanity.lean`, axioms propext, Classical.choice,
Quot.sound): one oscillating robot meets the goal on the admitted 1 × 2 grid
and fails on an admitted larger grid (3 × 4 at φ = 1, 5 × 6 at φ = 2), so some
algorithm meets the goal and not every algorithm does.

Rows: the results (Thm 6 p. 35, Vtwo22: two robots, two colours; Thm 7 p. 38,
Vtwo13: three robots, one colour) are FAITHFUL modulo D-start, D-towers and
D-opaque; the Lean table of Vtwo22 adds two pictures, because the published
rules never visit the centre of the 3 × 3 grid (a note for the user's
survey-data batch), and Vtwo22 from the paper's Fig. 22a start makes a tower
on grids with two rows or two columns, where Lean uses a designated start. The
lower bounds (Thm 1 p. 15, one robot; Thm 2 p. 17, two robots with one colour)
and the agents optimality are FAITHFUL. The colours optimality states the
two-robot half ("Two for two robots"); the "one for three" half needs no lower
bound (colours ≥ 1) and its upper half is the Vtwo13 row. -/
-- This variant is assembled on the general grid model of the paper
-- (`Assemble/LuminousGrid.lean`): every team, every number of colours, every
-- rule table on the canonical views; the rule reads only the view, so a robot
-- knows neither the size of the grid nor its coordinates.
noncomputable def model_grid_fsync_perpetual_chirality_phi2 : Model :=
  Assemble.LuminousGridPerpetual.assemblePerpChiralityPhi2

end MobilityMatters.Survey.ExplorationLuminous.Models
