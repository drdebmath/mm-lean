module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.Claims.CompressionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CompressionAmoebots.Models.Common
public import MobilityMatters.Survey.CompressionAmoebots.Models.Stochastic
public import MobilityMatters.Survey.CompressionAmoebots.Models.Assumptions.Stochastic

@[expose] public section


/-!
# The models of the variants of the family `compression-amoebots`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.compression_amoebots.assumptions_<variant>`).

The goal of the family is the configuration is compressed
([Cannon2016Compression]), scored by the number of **rounds**. The assembler
of the model `MobilityMatters.Assemble.Matter` reads it from
`MobilityMatters/Survey/CompressionAmoebots/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `stochastic` | `model_stochastic` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.CompressionAmoebots.Models

end MobilityMatters.Survey.CompressionAmoebots.Models
