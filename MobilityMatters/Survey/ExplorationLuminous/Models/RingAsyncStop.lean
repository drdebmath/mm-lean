module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousRingAsync
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ring_async_stop` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Rings, ASYNC, terminating, $\\varphi = 1$" of
the family `exploration-luminous`, as the survey records them:
`direction = undirected`, `dynamics = static`, `faults = none`,
`goal = terminating`, `memory = lights`, `network = ring`,
`scheduler = async`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_ring_async_stop : GraphRobotAxes where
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
  topology := .ring
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Rings, ASYNC, terminating, $\\varphi = 1$" of
the family `exploration-luminous`: the robots explore the graph, and either
stop for good or keep exploring it for ever ([Ooshita2022Ring]). -/
def goal_ring_async_stop : GraphRobotGoal where
  family := .explorationLuminous
  goal := .terminating
  measure := .robotsAndColours

/-- The **model** of the variant "Rings, ASYNC, terminating, $\\varphi = 1$"
of the family `exploration-luminous`: the robots explore the graph, and either
stop for good or keep exploring it for ever ([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Ooshita2022Ring] and their Lean reading** (hub task 248,
ruling of 22 Nov 2026; PDF pages): §2.1 p. 4, Def 2 p. 5, Theorem 15 p. 12,
Theorem 16 and Lemma 17 p. 14, §5 pp. 15-16.

Not a graph-robots model: `model_<v>` is the paper's model, from
`Assemble/LuminousRingAsync.lean` or `Assemble/LuminousRingPhi2.lean`; the
axes and the goal above are not read by it, so the graph-robots engine
findings (GR-async, GR-excl, GR3, GR4) do not apply. Since 13 Nov 2026 the
graph-robots memory `lights` admits s = 1 only (`Memory/Lights.lean` l. 21);
the engine is not used because it tells a robot `n` and writes its view in a
frame of the ring.

Ring and robots: unoriented ring `ZMod n`; robots anonymous, the light is the
only memory, `n` unknown (the rule reads only the view: "Robots do not know
n", "no other persistent memory"). View: own colour and the multisets of
colours on the nodes within distance φ (strong multiplicity with colours). No
chirality: on a symmetric view the scheduler chooses the direction of the
move. Towers allowed. Faults none.

Scheduler: true ASYNC (`AExec`, `Papers/Nagahama2023Ring.lean` l. 319-337):
Look, Compute and Move stages, moves on outdated views, every robot Looks
infinitely often.

Start: designated, chosen by the algorithm for each ring by the field
`start : ∀ n, Config`, towers allowed; the per-ring choice is more permissive
for the algorithm, so an impossibility row is at least as strong as the
source's.

Visibility φ = 1 (view (c_r, M_{i-1}, M_i, M_{i+1}), p. 5).

Instances: rings of n ≥ 3 nodes; Theorem 16 is for n ≥ 5 (p. 14) and does not
address n = 3, 4, so the model asks the upper row on more rings than the
source (met in Lean by `algorithm4Seq` for every n ≥ 3). Goal: `ExploresTermA`
(l. 348), every node visited and from some time on no robot enabled and no
robot with a pending action (Def 2 p. 5, "a suffix of E such that no robots
are enabled").

Rows: the result (Theorem 16), agents ≥ 4 (Theorem 15 p. 12, SSYNC, "Clearly
this impossibility result holds in the ASYNC model") and the agents optimality
are FAITHFUL. Colours optimality (two): PROVED
(`OneColourGeneral.optimal_colours_async_stop`, 6 Nov 2026): the upper half is
`optimal_colours_async_stop_upper`; for the lower half at most three robots
fail with any colours (`fewer_than_four_fail_async_stop`) and one colour fails
for every team of at least four robots from any designated start, towers
allowed (`OneColourGeneral.oneColourGap`, a tower scheduler under SSYNC). This
is the library's own proof: [Datta2013Local] covers adversarial towerless
starts, not this variant's designated start with towers. The open question
(SSYNC vs ASYNC for myopic luminous robots, §5 pp. 15-16) is text only (hub
task 248). -/
-- This variant is assembled on the paper's model with its ASYNC executions
-- (`Assemble/LuminousRingAsync.lean`): the graph-robots model tells a robot `n`,
-- writes its view in a frame of the ring and has no true ASYNC (stale views,
-- pending moves); the survey's robots have only their light, do not know `n`,
-- and see the paper's view.
noncomputable def model_ring_async_stop : Model :=
  Assemble.LuminousRingAsync.assembleStop

end MobilityMatters.Survey.ExplorationLuminous.Models
