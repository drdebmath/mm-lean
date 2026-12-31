module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `patrolling`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Patrolling.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **goal** of the family `patrolling`: the robots patrol the fence
([Czyzowicz2011Patrolling]), scored by the **idle time**.

The assembler of the model does not have a goal for this family yet, so this
is the smallest adapter for it: the family, and the measure the survey records
(`data/problems/patrolling.json`, §measures).
-/
def familyGoal : SearchGoal where
  family := .patrolling
  measure := .idleTime

end MobilityMatters.Survey.Patrolling.Models
