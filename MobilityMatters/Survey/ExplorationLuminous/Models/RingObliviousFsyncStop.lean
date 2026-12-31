module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousRing
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ring_oblivious_fsync_stop` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Rings, oblivious, FSYNC, terminating,
$\\varphi = 1$" of the family `exploration-luminous`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = none`,
`goal = terminating`, `memory = oblivious`, `network = ring`,
`scheduler = fsync`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_ring_oblivious_fsync_stop : GraphRobotAxes where
  scheduler := .fsync
  memory := .none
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
  topology := .ring
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Rings, oblivious, FSYNC, terminating,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_ring_oblivious_fsync_stop : GraphRobotGoal where
  family := .explorationLuminous
  goal := .terminating
  measure := .robotsAndColours

/-- The **model** of the variant "Rings, oblivious, FSYNC, terminating,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Ooshita2022Ring] / [Datta2013Local] and their Lean
reading** (hub task 250, 22 Nov 2026).

Ring: rings C_n, n >= 3 ([Ooshita2022Ring] §2 pp. 4-5; [Datta2013Local] §2 pp.
4-5): `World`.

View: phi = 1, the multisets of colours on the own node and both neighbours
(strong local multiplicity) and the own colour: `View`.

Orientation: unoriented, no chirality: `WellDefined`; a symmetric view's
direction is chosen by the scheduler: `Move.either`.

Synchrony: FSYNC: `Execution.IsFSYNC`.

Memory: the light is the only memory and n is unknown: `RingAlgo`.

Start: the algorithm designates its start, towers allowed ([Ooshita2022Ring]
§2.2 p. 5: "A solves P if there exists an initial configuration");
towerless-start lower bounds use the program class `TowerlessStart`.

Termination: a suffix with no enabled robot ([Ooshita2022Ring] Def. 2 p. 5;
[Datta2013Local] terminal configuration): `ExploresTerminating`.

The axes record above is the survey's and is not read by this model.

Sanity facts: scratch (ownscratch/lane2/Sanity250.lean), not library.

Colours: one colour (`onPrograms (fun a => a.colours = 1)`).

Start class (hub task 702): the agent lower bound, the result row and both
halves of the agents optimality are stated over the program class
`TowerlessStart` of [Datta2013Local] Definition 2.1 (p. 5); the upper halves
use the source's towerless block of five (`Datta2013Block.datta5`,
`datta5_towerless` ). Over all programs, with a towered designated start, four
robots suffice in this model (`RingStopFourOblivious.walker4Ring`,
`oblivious_fsync_result` ), so the model's agent number over all programs is
four, not five. -/
-- The paper's FSYNC ring semantics, restricted to one colour; stopping is view-dependent.
noncomputable def model_ring_oblivious_fsync_stop : Model :=
  Assemble.LuminousRing.assembleObliviousStop

end MobilityMatters.Survey.ExplorationLuminous.Models
