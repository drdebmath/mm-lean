module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Formalization.Claims.PartitioningPlane
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.PartitioningPlane.Models.KEpf
public import MobilityMatters.Survey.PartitioningPlane.Models.Assumptions.KEpf

@[expose] public section


/-!
# The models of the variants of the family `partitioning-plane`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.partitioning_plane.assumptions_<variant>`).

The goal of the family is the robots partition themselves into k groups of n/k
robots, each group at its own given fixed point visible as a landmark, and
stay there ([Bhagat2021kCircle], §1, k-EPF). The assembler of the model
`MobilityMatters.Assemble.Plane` reads it from
`MobilityMatters/Survey/PartitioningPlane/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `k-epf` | `model_k_epf` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.PartitioningPlane.Models

end MobilityMatters.Survey.PartitioningPlane.Models
