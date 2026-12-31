module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `separation-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.SeparationAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **goal** of the family `separation-amoebots`: the coloured particles
are separated ([Cannon2019Separation]), scored by the number of **rounds**.

The assembler of the model does not have a goal for this family yet, so this
is the smallest adapter for it: the family, and the measure the survey records
(`data/problems/separation-amoebots.json`, §measures).
-/
def familyGoal : MatterGoal where
  family := .separation
  measure := .rounds

end MobilityMatters.Survey.SeparationAmoebots.Models
