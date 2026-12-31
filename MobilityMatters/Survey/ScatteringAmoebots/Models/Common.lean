module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `scattering-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **goal** of the family `scattering-amoebots`: the particles scatter
([Navarra2025Scattering]), scored by the number of **rounds**.

It is the goal the assembler of the model already has. -/
def familyGoal : MatterGoal := scatteringGoal

end MobilityMatters.Survey.ScatteringAmoebots.Models
