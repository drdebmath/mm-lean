module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousRingAsync
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ring_async_perpetual` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Rings, ASYNC, perpetual, $\\varphi = 1$" of
the family `exploration-luminous`, as the survey records them:
`direction = undirected`, `dynamics = static`, `faults = none`,
`goal = perpetual`, `memory = lights`, `network = ring`, `scheduler = async`.
The axes the variant does not record are the defaults of the family. The
**crash budget** of the variant is `f = 0`: the number of robots that may
crash is a parameter of the variant and not of the instance. The **start
policy** is `designated` (S5). -/
def axes_ring_async_perpetual : GraphRobotAxes where
  scheduler := .async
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

/-- The **goal** of the variant "Rings, ASYNC, perpetual, $\\varphi = 1$" of
the family `exploration-luminous`: the robots explore the graph, and either
stop for good or keep exploring it for ever ([Ooshita2022Ring]). -/
def goal_ring_async_perpetual : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **model** of the variant "Rings, ASYNC, perpetual, $\\varphi = 1$" of
the family `exploration-luminous`: the robots explore the graph, and either
stop for good or keep exploring it for ever ([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
-/
-- This variant is assembled on the paper's model with its ASYNC executions
-- (`Assemble/LuminousRingAsync.lean`): the graph-robots model tells a robot `n`,
-- writes its view in a frame of the ring and has no true ASYNC (stale views,
-- pending moves); the survey's robots have only their light, do not know `n`,
-- and see the paper's view.
noncomputable def model_ring_async_perpetual : Model :=
  Assemble.LuminousRingAsync.assemble

end MobilityMatters.Survey.ExplorationLuminous.Models
