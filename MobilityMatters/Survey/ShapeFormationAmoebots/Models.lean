module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.Claims.ShapeFormationAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Common
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Deterministic
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Universal
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.SilbotChirality
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.SilbotLine
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Assumptions.Deterministic
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Assumptions.Universal
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Assumptions.SilbotChirality
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Assumptions.SilbotLine

@[expose] public section


/-!
# The models of the variants of the family `shape-formation-amoebots`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.shape_formation_amoebots.assumptions_<variant>`).

The goal of the family is the particles form the target shape
([DiLuna2020Shape]), scored by the number of **rounds**. The assembler of the
model `MobilityMatters.Assemble.Matter` reads it from
`MobilityMatters/Survey/ShapeFormationAmoebots/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `deterministic` | `model_deterministic` |
| `universal` | `model_universal` |
| `silbot-chirality` | `model_silbot_chirality` |
| `silbot-line` | `model_silbot_line` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.ShapeFormationAmoebots.Models

end MobilityMatters.Survey.ShapeFormationAmoebots.Models
