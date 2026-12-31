module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousRing
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ring_fsync_perpetual` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Rings, FSYNC, perpetual, $\\varphi = 1$" of
the family `exploration-luminous`, as the survey records them:
`direction = undirected`, `dynamics = static`, `faults = none`,
`goal = perpetual`, `memory = lights`, `network = ring`, `scheduler = fsync`.
The axes the variant does not record are the defaults of the family. The
**crash budget** of the variant is `f = 0`: the number of robots that may
crash is a parameter of the variant and not of the instance. The **start
policy** is `designated` (S5). -/
def axes_ring_fsync_perpetual : GraphRobotAxes where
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
  topology := .ring
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Rings, FSYNC, perpetual, $\\varphi = 1$" of
the family `exploration-luminous`: the robots explore the graph, and either
stop for good or keep exploring it for ever ([Ooshita2022Ring]). -/
def goal_ring_fsync_perpetual : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **model** of the variant "Rings, FSYNC, perpetual, $\\varphi = 1$" of
the family `exploration-luminous`: the robots explore the graph, and either
stop for good or keep exploring it for ever ([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Ooshita2022Ring] and their Lean reading** (hub task 249,
ruling of 22 Nov 2026; PDF pages): §2.1 p. 3, Thm 3 and §3.1 p. 7, Lemmas 5, 6
p. 8.

Ring: "The nodes v0, …, vn−1 form an undirected and unoriented ring" (§2.1 p.
3): `Assemble.LuminousRing.assemble`, every ring `C_n` with `3 ≤ n`. Robots:
anonymous, with a light as their only memory (`RingAlgo.rule`), "Robots do not
know n", the φ = 1 view of the paper (`Papers/Ooshita2022Ring.lean`, `View` ),
no chirality (`WellDefined`), FSYNC (`SolvesFSYNC`); goal Definition 1
(`ExploresPerpetually`); a designated start chosen by the algorithm (towers
allowed, which only strengthens the lower bounds); the measures are the team
and the number of colours. No faults. The family goal file `Goal.lean` is not
read by this model.

D1: Theorem 3 (p. 7) reads "Algorithm 1 solves perpetual exploration from
initial configurations GW and WG for n ≥ 2"; the model excludes n = 2 (a ring
of two nodes is a multigraph). At n = 2 the theorem is trivial (both nodes are
occupied for ever), so nothing of substance is lost; the result row is
otherwise FAITHFUL.

Rows: the one-robot lower bound is §3.1 p. 7 ("two robots are necessary"), the
two-colour lower bound for two robots is Lemmas 5, 6 p. 8 (n ≥ 6,
configurations GG and WW unsolvable), both read uniformly over every ring n ≥
3: FAITHFUL. The sources [agents] and [colours] are the survey's optimality
records, not papers. The colour note's "with one colour, three robots suffice"
(the case f = 0 of [Ooshita2025Colors]) is the survey's own remark, not a row.

Axes not read: `memory := .both` and `exclusivity := .towers` (the axes above)
are labels of the survey's axes; the paper model gives a robot only its light
and does not read them. -/
-- This variant is assembled on the paper's model (`Assemble/LuminousRing.lean`):
-- the graph-robots model gives a luminous robot memory besides its light, tells
-- it `n`, and writes its view in a frame of the ring; the survey's robots have
-- only their light, do not know `n`, and see the paper's view.
noncomputable def model_ring_fsync_perpetual : Model :=
  Assemble.LuminousRing.assemble { goal := .perpetual }

end MobilityMatters.Survey.ExplorationLuminous.Models
