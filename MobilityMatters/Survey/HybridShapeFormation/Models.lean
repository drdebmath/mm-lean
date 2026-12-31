module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.Claims.HybridShapeFormation
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.HybridShapeFormation.Models.Common
public import MobilityMatters.Survey.HybridShapeFormation.Models.Planar
public import MobilityMatters.Survey.HybridShapeFormation.Models.Space
public import MobilityMatters.Survey.HybridShapeFormation.Models.Assumptions.Planar
public import MobilityMatters.Survey.HybridShapeFormation.Models.Assumptions.Space

@[expose] public section


/-!
# The models of the variants of the family `hybrid-shape-formation`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.hybrid_shape_formation.assumptions_<variant>`).

The goal of the family is the tiles form the target shape ([Gmyr2020Tile]),
scored by the number of **rounds**. The assembler of the model
`MobilityMatters.Assemble.Matter` reads it from
`MobilityMatters/Survey/HybridShapeFormation/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `planar` | `model_planar` |
| `space` | `model_space` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.HybridShapeFormation.Models

end MobilityMatters.Survey.HybridShapeFormation.Models
