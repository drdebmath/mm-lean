module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.Claims.CentralisedTransformations
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CentralisedTransformations.Models.Common
public import MobilityMatters.Survey.CentralisedTransformations.Models.Rotation
public import MobilityMatters.Survey.CentralisedTransformations.Models.Sliding
public import MobilityMatters.Survey.CentralisedTransformations.Models.Assumptions.Rotation
public import MobilityMatters.Survey.CentralisedTransformations.Models.Assumptions.Sliding

@[expose] public section


/-!
# The models of the variants of the family `centralised-transformations`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.centralised_transformations.assumptions_<variant>`).

The goal of the family is the modules are transformed into the target shape
([Michail2019Transformation]), scored by the number of **moves**. The
assembler of the model `MobilityMatters.Assemble.Matter` reads it from
`MobilityMatters/Survey/CentralisedTransformations/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `rotation` | `model_rotation` |
| `sliding` | `model_sliding` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.CentralisedTransformations.Models

end MobilityMatters.Survey.CentralisedTransformations.Models
