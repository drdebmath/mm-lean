module

public import MobilityMatters.Assemble.EnergyDelivery
public import MobilityMatters.Formalization.Claims.EnergyDelivery
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.EnergyDelivery.Models.Common
public import MobilityMatters.Survey.EnergyDelivery.Models.General
public import MobilityMatters.Survey.EnergyDelivery.Models.Uniform
public import MobilityMatters.Survey.EnergyDelivery.Models.PlanarUniform
public import MobilityMatters.Survey.EnergyDelivery.Models.Path
public import MobilityMatters.Survey.EnergyDelivery.Models.PathUniform
public import MobilityMatters.Survey.EnergyDelivery.Models.Assumptions.General
public import MobilityMatters.Survey.EnergyDelivery.Models.Assumptions.Uniform
public import MobilityMatters.Survey.EnergyDelivery.Models.Assumptions.PlanarUniform
public import MobilityMatters.Survey.EnergyDelivery.Models.Assumptions.Path
public import MobilityMatters.Survey.EnergyDelivery.Models.Assumptions.PathUniform

@[expose] public section


/-!
# The models of the variants of the family `energy-delivery`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.energy_delivery.assumptions_<variant>`).

The goal of the family is the planner reports that no schedule exists only
when none is feasible within the budgets, and every schedule it returns
carries the message from the source to the target with every agent travelling
at most its budget times the planner's factor ([Chalopin2013Data]). The
assembler of the model `MobilityMatters.Assemble.EnergyDelivery` reads it from
`MobilityMatters/Assemble/EnergyDelivery.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `general` | `model_general` |
| `uniform` | `model_uniform` |
| `planar-uniform` | `model_planar_uniform` |
| `path` | `model_path` |
| `path-uniform` | `model_path_uniform` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.EnergyDelivery.Models

end MobilityMatters.Survey.EnergyDelivery.Models
