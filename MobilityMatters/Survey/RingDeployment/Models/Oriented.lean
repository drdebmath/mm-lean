module

public import MobilityMatters.Assemble.GraphRobots
public import MobilityMatters.Assemble.RingDeploymentTeam
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.RingDeployment.Models.Common

@[expose] public section

/-!
# The model of the variant `oriented` of the family `ring-deployment`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.RingDeployment.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.RingDeploymentTeam

/-- The **axes** of the variant "Oriented ring, asynchronous, oblivious" of
the family `ring-deployment`, as the survey records them: `body = point`,
`faults = none`, `frames = chirality`, `opacity = transparent`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. The **crash budget** of the variant is `f = 0`: the
number of robots that may crash is a parameter of the variant and not of the
instance. The **start policy** is `arbitrary` (S5). -/
def axes_oriented : GraphRobotAxes where
  scheduler := .async
  memory := .none
  chirality := .none
  frames := .chirality
  goal := .terminating
  topology := .ring
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  multiplicity := .none
  exclusivity := .towers
  dynamics := .static
  direction := .undirected
  body := .point
  opacity := .transparent
  movement := .nonRigid
  planeVisibility := .unlimited
  visibility := .phi1
  crashes := 0
  start := .arbitrary
  faultsConsistent := by decide

/-- The **goal** of the variant "Oriented ring, asynchronous, oblivious" of
the family `ring-deployment`: the robots deploy themselves uniformly on the
ring ([Flocchini2008Deployment]). -/
def goal_oriented : GraphRobotGoal where
  family := .ringDeployment
  goal := .terminating
  measure := .timeAndColours

/-- The **model** of the variant "Oriented ring, asynchronous, oblivious" of
the family `ring-deployment`: the robots deploy themselves uniformly on the
ring ([Flocchini2008Deployment]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
-/
-- One rule, run by the team of the instance and told it
-- (`Assemble.RingDeploymentTeam.assembleT`); the robot locates the others in its
-- own frame. The instances the sources exclude are removed (`Model.excluding
-- startDistinct`): a start with two robots on one point is not an instance
-- ([Flocchini2008Deployment] §3 places the sensors at distinct points).
noncomputable def model_oriented : Model :=
  (Assemble.RingDeploymentTeam.assembleT axes_oriented goal_oriented).excluding startDistinct

/-- The team belongs to the instance. -/
theorem model_oriented_teamAt (u : model_oriented.Algo) (w : model_oriented.World) :
    model_oriented.teamAt u w = model_oriented.team w := by
  exact Assemble.RingDeploymentTeam.assembleT_teamAt axes_oriented goal_oriented u w

end MobilityMatters.Survey.RingDeployment.Models
