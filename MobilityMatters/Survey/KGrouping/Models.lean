module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Formalization.Claims.KGrouping
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.KGrouping.Models.NoCompass
public import MobilityMatters.Survey.KGrouping.Models.Assumptions.NoCompass

@[expose] public section


/-!
# The models of the variants of the family `k-grouping`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.k_grouping.assumptions_<variant>`).

The goal of the family is the robots, starting on distinct points, split into
k groups of n/k robots that converge, the groups staying more than 2η apart
([Efrima2009Partition], §1). The assembler of the model
`MobilityMatters.Assemble.Plane` reads it from
`MobilityMatters/Survey/KGrouping/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `equal-groups` | **none**: follow-up task: the crash faults of [Efrima2009Partition] §2 (hub task 122 models the variant `no-compass` only) |
| `no-compass` | `model_no_compass` |
| `randomized-ssync` | **none**: follow-up task: the randomized SSYNC model of [Efrima2009Partition] §2.3 (hub task 122 models the variant `no-compass` only) |

The variants with **no** model, and why:

* `equal-groups`: follow-up task: the crash faults of [Efrima2009Partition]
§2 (hub task 122 models the variant `no-compass` only).
* `randomized-ssync`: follow-up task: the randomized SSYNC model of
[Efrima2009Partition] §2.3 (hub task 122 models the variant `no-compass`
only).

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.KGrouping.Models

end MobilityMatters.Survey.KGrouping.Models
