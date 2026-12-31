module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousTorus
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetualChiralityPhi2
public import MobilityMatters.Assemble.LuminousTorus.TorusFsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# The model of the variant `torus_fsync_perpetual_chirality_phi2` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Tori, FSYNC, perpetual, chirality, $\\varphi
= 2$" of the family `exploration-luminous`, as the survey records them:
`chirality = common`, `direction = undirected`, `dynamics = static`,
`faults = none`, `goal = perpetual`, `memory = lights`, `network = torus`,
`scheduler = fsync`, `visibility = phi-2`. The axes the variant does not
record are the defaults of the family. The **crash budget** of the variant is
`f = 0`: the number of robots that may crash is a parameter of the variant and
not of the instance. The **start policy** is `designated` (S5). -/
def axes_torus_fsync_perpetual_chirality_phi2 : GraphRobotAxes where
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
  topology := .torus
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Tori, FSYNC, perpetual, chirality, $\\varphi
= 2$" of the family `exploration-luminous`: the robots explore the graph, and
either stop for good or keep exploring it for ever ([Ooshita2022Ring]). -/
def goal_torus_fsync_perpetual_chirality_phi2 : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **model** of the variant "Tori, FSYNC, perpetual, chirality, $\\varphi
= 2$" of the family `exploration-luminous`: the robots explore the graph, and
either stop for good or keep exploring it for ever ([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Darwich2023Torus] and their Lean reading** (hub task
252, ruling of 22 Nov 2026; line numbers of the TCS version, HAL
hal-04323448). The model is `paperTorusModel` with `rotFrames`
(`Assemble/LuminousTorus.lean`).

Torus: the (C,R)-torus of §3 (l. 96-100); `TorusWorld` has C, R ≥ 3 (l. 310)
and the model admits `2 * alg.robots + 1 ≤ C ∧ 2 * alg.robots + 1 ≤ R` (l.
329) = the paper's "C, R ≥ nΦ + 1" with Φ = 2 (l. 119).

Robots: anonymous, uniform, a light of `colours` colours and no other memory
(`TorusAlgo`, l. 208-214; oblivious = one colour); the rule reads only the
view, which carries no torus size (l. 24, 206). Paper: (Cl, Init, T), T :
Views → move × Cl (l. 161-163).

Start: one designated configuration per torus (`start`, l. 214; distinct
positions are the first conjunct of `SolvesTorus` ); the paper's Init is a
non-empty set per torus (l. 161-162), so a singleton Init is a paper algorithm
and the paper's impossibilities apply.

View, Φ = 2: the snapshot of the nodes within distance two, own node included
(l. 106-110, 120-122), in twelve slots (`TView`, `viewT`, l. 184-190); opacity
("if three robots are aligned, the two extremities cannot see each other", l.
113-115): the far straight node is hidden when the middle one is occupied,
diagonal nodes never (`wcell`, l. 139).

Common chirality: the four rotations (`rotFrames`, l. 72; the paper's IT, l.
143-147); self-inconsistent frames, chosen per robot and round (l. 150-153)
among those realising the canonical view (`AdmissibleT`, l. 232). FSYNC (l.
105): `stepT` /`runT` (l. 218-224). No faults, no termination; time is not
measured.

Goal: exclusive perpetual exploration, [Darwich2023Torus] Def. 1 (l. 178-180),
read by the model's own `SolvesTorus` (l. 241: distinct start, no co-location,
no swaps, every node occupied infinitely often), not by the family goal
`Survey/ExplorationLuminous/Goal.lean`: the generated goal sentence above (the
stop-or-perpetual goal of [Ooshita2022Ring]) is the family's and is not what
this model checks. The paper does not assume non-swap in its impossibilities
(l. 127-128), so the Lean lower bounds (over exclusive solvers) are implied
by, and weaker than, the paper's.

Axes not read: `memory := .both`, `exclusivity := .towers` and
`opacity := .transparent` in the axes record are the survey's labels; the
paper model does not read them (no memory besides the light, exclusivity is in
`SolvesTorus`, opacity is in `wcell` ).

Rows: the 3-robot, 2-colour result is a survey inference from A1 (Thm 4, l.
342-351, stated for Φ = 1: a rule ignoring the distance-two slots emulates A1;
opacity hides only distance-two nodes; sides ≥ 7 ≥ 4), FAITHFUL as an
inference and proved by a searched program, not A1. The 4-robot oblivious
result (A3, Thm 6, l. 387, 423), Thm 1 (agents ≥ 3, l. 225-227; Lemma 1 also
excludes one robot), Thm 2 (three oblivious robots, l. 233-235) and both
optimalities (§6.1 l. 297-298; the colours row is stated for three-robot
teams) are FAITHFUL.

Sanity (library): Q4 meets the goal on the 9 × 9 torus
(`GeneratedTorusLower.lb_agents_chirality_phi2_met`); two robots fail on some
admitted torus (`Theorems/TorusTwoRobotsFail.lean`, `two_robots_fail` ). -/
-- This variant is assembled on the torus model of the paper
-- (`Assemble/LuminousTorus.lean`): every torus, every team, every number of
-- colours, every rule table on the canonical views with phi = 2 and opacity,
-- exclusivity; the rule reads only the view, so a robot does not know the size
-- of the torus.
noncomputable def model_torus_fsync_perpetual_chirality_phi2 : Model :=
  Assemble.LuminousTorus.assembleChirality

end MobilityMatters.Survey.ExplorationLuminous.Models
