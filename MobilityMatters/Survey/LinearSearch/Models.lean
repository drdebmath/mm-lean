module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Formalization.Claims.LinearSearch
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LinearSearch.Models.Common
public import MobilityMatters.Survey.LinearSearch.Models.Line
public import MobilityMatters.Survey.LinearSearch.Models.Rays
public import MobilityMatters.Survey.LinearSearch.Models.LineRandomized
public import MobilityMatters.Survey.LinearSearch.Models.RaysRandomized
public import MobilityMatters.Survey.LinearSearch.Models.LineCrash
public import MobilityMatters.Survey.LinearSearch.Models.LineByzantine
public import MobilityMatters.Survey.LinearSearch.Models.TwoSpeeds
public import MobilityMatters.Survey.LinearSearch.Models.Assumptions.Line
public import MobilityMatters.Survey.LinearSearch.Models.Assumptions.Rays
public import MobilityMatters.Survey.LinearSearch.Models.Assumptions.LineRandomized
public import MobilityMatters.Survey.LinearSearch.Models.Assumptions.RaysRandomized
public import MobilityMatters.Survey.LinearSearch.Models.Assumptions.LineCrash
public import MobilityMatters.Survey.LinearSearch.Models.Assumptions.LineByzantine
public import MobilityMatters.Survey.LinearSearch.Models.Assumptions.TwoSpeeds

@[expose] public section


/-!
# The models of the variants of the family `linear-search`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.linear_search.assumptions_<variant>`).

The goal of the family is a robot reaches the target
([BaezaYates1993Searching]), scored by the **competitive ratio**. The
assembler of the model `MobilityMatters.Assemble.Search` reads it from
`MobilityMatters/Survey/LinearSearch.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `line` | `model_line` |
| `rays` | `model_rays` |
| `line-randomized` | `model_line_randomized` |
| `rays-randomized` | `model_rays_randomized` |
| `line-crash` | `model_line_crash` |
| `line-byzantine` | `model_line_byzantine` |
| `two-speeds` | `model_two_speeds` |
| `line-emerging` | **none**: the assembler has no value `emerges` for the axis `emergence` |
| `line-two-emerging` | **none**: the assembler has no value `emerges` for the axis `emergence` |
| `line-three-emerging` | **none**: the assembler has no value `emerges` for the axis `emergence` |

The variants with **no** model, and why:

* `line-emerging`: the assembler has no value `emerges` for the axis
`emergence`.
* `line-two-emerging`: the assembler has no value `emerges` for the axis
`emergence`.
* `line-three-emerging`: the assembler has no value `emerges` for the axis
`emergence`.

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.LinearSearch.Models

end MobilityMatters.Survey.LinearSearch.Models
