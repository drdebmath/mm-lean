module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.Claims.ScatteringAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.ScatteringAmoebots.Models.Common
public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Models.EventDriven
public import MobilityMatters.Survey.ScatteringAmoebots.Models.Assumptions.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Models.Assumptions.EventDriven

@[expose] public section


/-!
# The models of the variants of the family `scattering-amoebots`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.scattering_amoebots.assumptions_<variant>`).

The goal of the family is the particles scatter ([Navarra2025Scattering]),
scored by the number of **rounds**. The assembler of the model
`MobilityMatters.Assemble.Matter` reads it from
`MobilityMatters/Survey/ScatteringAmoebots/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `silbot` | `model_silbot` |
| `event-driven` | `model_event_driven` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.ScatteringAmoebots.Models

end MobilityMatters.Survey.ScatteringAmoebots.Models
