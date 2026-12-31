module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `collision-free-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.CollisionFree

/-- The **goal** of the family `collision-free-exploration`: every agent (or
the team) visits every node and every agent stops, and no two agents are ever
on one node ([Czyzowicz2017Collisionfree], [Bhagat2025Deterministic]).

It is the goal the assembler of the model already has. -/
def familyGoal : CFGoal := collisionFreeGoal

end MobilityMatters.Survey.CollisionFreeExploration.Models
