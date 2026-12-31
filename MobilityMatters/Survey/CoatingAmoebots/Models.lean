module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.Claims.CoatingAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CoatingAmoebots.Models.Common
public import MobilityMatters.Survey.CoatingAmoebots.Models.Universal
public import MobilityMatters.Survey.CoatingAmoebots.Models.Silbot
public import MobilityMatters.Survey.CoatingAmoebots.Models.Assumptions.Universal
public import MobilityMatters.Survey.CoatingAmoebots.Models.Assumptions.Silbot

@[expose] public section


/-!
# The models of the variants of the family `coating-amoebots`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.coating_amoebots.assumptions_<variant>`).

The goal of the family is the particles coat the object
([Derakhshandeh2017Coating]), scored by the number of **rounds**. The
assembler of the model `MobilityMatters.Assemble.Matter` reads it from
`MobilityMatters/Survey/CoatingAmoebots/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `universal` | `model_universal` |
| `silbot` | `model_silbot` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.CoatingAmoebots.Models

end MobilityMatters.Survey.CoatingAmoebots.Models
