module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Formalization.Claims.Chauffeuring
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Chauffeuring.Models.Common
public import MobilityMatters.Survey.Chauffeuring.Models.Any
public import MobilityMatters.Survey.Chauffeuring.Models.One
public import MobilityMatters.Survey.Chauffeuring.Models.Two
public import MobilityMatters.Survey.Chauffeuring.Models.Assumptions.Any
public import MobilityMatters.Survey.Chauffeuring.Models.Assumptions.One
public import MobilityMatters.Survey.Chauffeuring.Models.Assumptions.Two

@[expose] public section


/-!
# The models of the variants of the family `chauffeuring`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.chauffeuring.assumptions_<variant>`).

The goal of the family is a robot carries the crashed robot to one of the
exits ([Pattanayak2019Chauffeuring]), scored by the **competitive ratio**. The
assembler of the model `MobilityMatters.Assemble.Search` reads it from
`MobilityMatters/Survey/Chauffeuring/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `any` | `model_any` |
| `one` | `model_one` |
| `two` | `model_two` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.Chauffeuring.Models

end MobilityMatters.Survey.Chauffeuring.Models
