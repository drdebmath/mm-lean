module

public import MobilityMatters.Assemble.GraphRobots
public import MobilityMatters.Assemble.RingDeploymentTeam
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `ring-deployment`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.RingDeployment.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.RingDeploymentTeam

/-- **The source exclusion of the family** (`SOURCE_EXCLUSIONS` of
`scripts/generate_models.py`): no two robots start on the same point
([Flocchini2008Deployment] §3: "We assume that initially no two sensors are placed
at the same location"); from a start with all robots on one point, robots that are
activated together see the same view and never separate. -/
def startDistinct {U : Type} (_ : U) (w : CircleTeamInstance) : Prop :=
  Function.Injective w.start

end MobilityMatters.Survey.RingDeployment.Models
