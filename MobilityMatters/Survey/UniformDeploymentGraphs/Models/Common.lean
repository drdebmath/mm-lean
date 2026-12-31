module

public import MobilityMatters.Assemble.UniformDeployment
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `uniform-deployment-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment

/-- The **goal** of the family `uniform-deployment-graphs`: in every
admissible run (fair schedule; at most one missing edge per step on a
1-interval connected ring) the agents reach, and stop on, distinct nodes that
are evenly spread -- every two consecutive agents at distance floor(n/k) or
ceil(n/k) -- or, for almost uniform deployment, all agents but one do
([Shibata2022Almost], §2).

It is the goal the assembler of the model already has. -/
def familyGoal : UDGoal := deploymentGoal

end MobilityMatters.Survey.UniformDeploymentGraphs.Models
