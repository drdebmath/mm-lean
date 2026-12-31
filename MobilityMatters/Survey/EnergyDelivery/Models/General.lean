module

public import MobilityMatters.Assemble.EnergyDelivery
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.EnergyDelivery.Models.Common

@[expose] public section

/-!
# The model of the variant `general` of the family `energy-delivery`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.EnergyDelivery.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.EnergyDelivery

/-- The **axes** of the variant "Arbitrary graphs" of the family
`energy-delivery`, as the survey records them: `direction = undirected`,
`dynamics = static`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_general : EDAxes where
  budgets := .individual
  direction := .undirected
  dynamics := .static
  graph := .arbitrary

/-- The **model** of the variant "Arbitrary graphs" of the family
`energy-delivery`: the planner reports that no schedule exists only when none
is feasible within the budgets, and every schedule it returns carries the
message from the source to the target with every agent travelling at most its
budget times the planner's factor ([Chalopin2013Data]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over. -/
noncomputable def model_general : Model :=
  assemble axes_general familyGoal

/-- The team belongs to the instance (the assembler reads it there). -/
theorem model_general_teamAt (u : model_general.Algo) (w : model_general.World) :
    model_general.teamAt u w = model_general.team w := rfl

end MobilityMatters.Survey.EnergyDelivery.Models
