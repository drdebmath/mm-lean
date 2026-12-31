module

public import MobilityMatters.Assemble.EnergyDelivery
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `energy-delivery`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.EnergyDelivery.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.EnergyDelivery

/-- The **goal** of the family `energy-delivery`: the planner reports that no
schedule exists only when none is feasible within the budgets, and every
schedule it returns carries the message from the source to the target with
every agent travelling at most its budget times the planner's factor
([Chalopin2013Data]).

It is the goal the assembler of the model already has. -/
def familyGoal : EDGoal := deliveryGoal

end MobilityMatters.Survey.EnergyDelivery.Models
