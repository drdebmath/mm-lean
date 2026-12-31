module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousRingPhi2
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ring_async_perpetual_phi2` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Rings, ASYNC, perpetual, $\\varphi \\ge 2$"
of the family `exploration-luminous`, as the survey records them:
`direction = undirected`, `dynamics = static`, `faults = none`,
`goal = perpetual`, `memory = lights`, `network = ring`, `scheduler = async`,
`visibility = phi-2`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_ring_async_perpetual_phi2 : GraphRobotAxes where
  scheduler := .async
  memory := .both
  visibility := .phi2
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

/-- The **goal** of the variant "Rings, ASYNC, perpetual, $\\varphi \\ge 2$"
of the family `exploration-luminous`: the robots explore the graph, and either
stop for good or keep exploring it for ever ([Ooshita2022Ring]). -/
def goal_ring_async_perpetual_phi2 : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **model** of the variant "Rings, ASYNC, perpetual, $\\varphi \\ge 2$"
of the family `exploration-luminous`: the robots explore the graph, and either
stop for good or keep exploring it for ever ([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Nagahama2023Ring] and their Lean reading** (hub task
248, ruling of 22 Nov 2026; PDF pages): §2.1 p. 3, Defs 1-2 p. 4, Theorem 1 p.
5, §3 p. 5, Lemma 3 p. 6, Table 1 p. 2.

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

Visibility: φ = 2 only ("Throughout the paper, we consider the case of φ ≥ 2",
p. 4): declared deviation, the rows hold for φ = 2; φ ≥ 3 is NOT FORMALISED.

Instances: rings of n ≥ 5 nodes (Theorem 1, "for n ≥ 5 in the ASYNC model", p.
5). Goal: `ExploresPerpA` (l. 339), every node visited infinitely often by
some robot, the survey's goal ([Ooshita2022Ring] Def 1 p. 5);
[Nagahama2023Ring] Def 1 p. 4 asks every robot to visit every node infinitely
often (stronger): the upper row is read on the weaker goal (Algorithm 1 meets
both), the lower rows on the weaker goal are stronger.

Rows: the result (Theorem 1), agents ≥ 2 (§3 p. 5) and colours ≥ 2 for two
robots (Lemma 3 p. 6, n ≥ 2φ + 4) and their optimality rows are FAITHFUL (hub
task 248). -/
-- This variant is assembled on the model of [Nagahama2023Ring] with phi = 2 and
-- its ASYNC executions (`Assemble/LuminousRingPhi2.lean`): the graph-robots
-- model tells a robot `n`, writes its view in a frame of the ring and has no
-- true ASYNC (stale views, pending moves); the survey's robots have only their
-- light, do not know `n`, and see the multisets of colours within distance two.
noncomputable def model_ring_async_perpetual_phi2 : Model :=
  Assemble.LuminousRingPhi2.assemblePerpetual

end MobilityMatters.Survey.ExplorationLuminous.Models
