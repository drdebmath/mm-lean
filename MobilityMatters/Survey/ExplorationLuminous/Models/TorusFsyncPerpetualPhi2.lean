module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousTorus
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetualPhi2
public import MobilityMatters.Assemble.LuminousTorus.TorusFsyncPerpetualPhi2

@[expose] public section

/-!
# The model of the variant `torus_fsync_perpetual_phi2` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Tori, FSYNC, perpetual, no chirality,
$\\varphi = 2$" of the family `exploration-luminous`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = none`,
`goal = perpetual`, `memory = lights`, `network = torus`, `scheduler = fsync`,
`visibility = phi-2`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_torus_fsync_perpetual_phi2 : GraphRobotAxes where
  scheduler := .fsync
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
  topology := .torus
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Tori, FSYNC, perpetual, no chirality,
$\\varphi = 2$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_torus_fsync_perpetual_phi2 : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **model** of the variant "Tori, FSYNC, perpetual, no chirality,
$\\varphi = 2$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
-/
-- This variant is assembled on the torus model of the paper
-- (`Assemble/LuminousTorus.lean`): every torus, every team, every number of
-- colours, every rule table on the canonical views with phi = 2 and opacity,
-- exclusivity; the rule reads only the view, so a robot does not know the size
-- of the torus.
noncomputable def model_torus_fsync_perpetual_phi2 : Model :=
  Assemble.LuminousTorus.assemble

end MobilityMatters.Survey.ExplorationLuminous.Models
