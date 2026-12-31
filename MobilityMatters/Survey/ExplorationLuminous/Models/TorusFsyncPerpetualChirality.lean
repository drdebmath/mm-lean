module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousTorusPhi1
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetualChirality
public import MobilityMatters.Assemble.LuminousTorusPhi1.TorusFsyncPerpetualChirality

@[expose] public section

/-!
# The model of the variant `torus_fsync_perpetual_chirality` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Tori, FSYNC, perpetual, chirality, $\\varphi
= 1$" of the family `exploration-luminous`, as the survey records them:
`chirality = common`, `direction = undirected`, `dynamics = static`,
`faults = none`, `goal = perpetual`, `memory = lights`, `network = torus`,
`scheduler = fsync`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_torus_fsync_perpetual_chirality : GraphRobotAxes where
  scheduler := .fsync
  memory := .both
  visibility := .phi1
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
= 1$" of the family `exploration-luminous`: the robots explore the graph, and
either stop for good or keep exploring it for ever ([Ooshita2022Ring]). -/
def goal_torus_fsync_perpetual_chirality : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **model** of the variant "Tori, FSYNC, perpetual, chirality, $\\varphi
= 1$" of the family `exploration-luminous`: the robots explore the graph, and
either stop for good or keep exploring it for ever ([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Darwich2023Torus] and their Lean reading** (hub task
251, ruling of 22 Nov 2026; line numbers of the TCS version, HAL
hal-04323448).

Common chirality: the four rotations (`rotFrames`; l. 145).

Torus: the (C,R)-torus of §3 (l. 96-100); `TorusWorld` has C, R ≥ 3 and the
model admits `alg.robots + 1 ≤ C ∧ alg.robots + 1 ≤ R`
(`Assemble/LuminousTorusPhi1.lean` l. 202) = the paper's "C, R ≥ nΦ + 1" with
Φ = 1 (l. 119).

Robots: anonymous, uniform, a light of `colours` colours and no other memory
(`TorusAlgo`, l. 88-94; oblivious = one colour); the rule reads only the view,
which carries no torus size (D1 of hub task 251: the axes record
`memory := .both`, which the model does not read). Paper: (Cl, Init, T), T :
Views → move × Cl (l. 161-163).

Start: one designated configuration per torus with distinct positions
(`start`, l. 94; first conjunct of `SolvesTorus` ); the paper's Init is a
non-empty set per torus (l. 161-162), so a singleton Init is a paper algorithm
and the paper's impossibilities apply; A1/A2 run from one chosen start
(footnotes 1, 3).

View, Φ = 1: own colour, own-node content and the four neighbours up to the
frames (`viewT`, l. 83); the adversary picks any frame realising the canonical
copy (`AdmissibleT`, l. 110). Equivalent to the paper's f ∈ IT / f⁻¹(d) (l.
143-157) for frame groups (argued in the contract of hub task 251, not
machine-checked). Robots are opaque in the paper (l. 113); opacity has no
effect at Φ = 1 (the axes record `opacity := .transparent`, not read by the
model).

Self-inconsistent frames, chosen per robot and round (l. 150-153): `σ t i`.
FSYNC (l. 105): `stepT` /`runT`. No faults, no termination; time is not
measured (rows use `Bound.finite` ).

Goal (D3 of hub task 251): exclusive perpetual exploration, [Darwich2023Torus]
Def. 1 (l. 178-180), read by the model's own `SolvesTorus` (l. 117: no
co-location, no swaps, every node occupied at some t ≥ T for every T), not by
the family goal `Survey/ExplorationLuminous/Goal.lean` (the stop-or-perpetual
goal of [Ooshita2022Ring] quoted above). Exclusivity is built into the goal
(the axes record `exclusivity := .towers`, not read by the model). The paper
does not assume non-swap in its impossibilities (l. 127-128), so the Lean
lower bounds (over exclusive solvers) are implied by, and weaker than, the
paper's.

Rows: A1 (Thm 4, l. 342-351: 3 robots, 2 colours), Thm 1, Thm 2 and the agents
optimality are FAITHFUL. The colours optimality is restated to three-robot
teams (Thm 2 is for three robots; §6.1 l. 297-298), the source's scope; the
all-teams `ColourComplexityIs M 2` is not stated by the source (open in Lean).
-/
-- This variant is assembled on the torus model of the paper with phi = 1
-- (`Assemble/LuminousTorusPhi1.lean`): every torus, every team, every number of
-- colours, every rule table on the canonical views of the four neighbours,
-- exclusivity; the graph-robots model tells a robot the size of the torus.
noncomputable def model_torus_fsync_perpetual_chirality : Model :=
  Assemble.LuminousTorusPhi1.assembleChirality

end MobilityMatters.Survey.ExplorationLuminous.Models
