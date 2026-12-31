module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.Claims.ConvexHullAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.ConvexHullAmoebots.Models.Common
public import MobilityMatters.Survey.ConvexHullAmoebots.Models.Basic
public import MobilityMatters.Survey.ConvexHullAmoebots.Models.Assumptions.Basic

@[expose] public section


/-!
# The models of the variants of the family `convex-hull-amoebots`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.convex_hull_amoebots.assumptions_<variant>`).

The goal of the family is the particles form the convex hull of the object
([Daymude2020Hull]), scored by the number of **rounds**. The assembler of the
model `MobilityMatters.Assemble.Matter` reads it from
`MobilityMatters/Survey/ConvexHullAmoebots/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `basic` | `model_basic` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.ConvexHullAmoebots.Models

end MobilityMatters.Survey.ConvexHullAmoebots.Models
