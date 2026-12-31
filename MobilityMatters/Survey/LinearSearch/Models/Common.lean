module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `linear-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LinearSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **goal** of the family `linear-search`: a robot reaches the target
([BaezaYates1993Searching]), scored by the **competitive ratio**.

It is the goal the assembler of the model already has. -/
def familyGoal : SearchGoal := linearSearchGoal

end MobilityMatters.Survey.LinearSearch.Models
