module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.Claims.EnergyDistributionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.EnergyDistributionAmoebots.Models.Common
public import MobilityMatters.Survey.EnergyDistributionAmoebots.Models.Unfair
public import MobilityMatters.Survey.EnergyDistributionAmoebots.Models.Assumptions.Unfair

@[expose] public section


/-!
# The models of the variants of the family `energy-distribution-amoebots`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.energy_distribution_amoebots.assumptions_<variant>`).

The goal of the family is the energy is distributed among the particles
([Daymude2021Energy]), scored by the number of **rounds**. The assembler of
the model `MobilityMatters.Assemble.Matter` reads it from
`MobilityMatters/Survey/EnergyDistributionAmoebots/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `unfair` | `model_unfair` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.EnergyDistributionAmoebots.Models

end MobilityMatters.Survey.EnergyDistributionAmoebots.Models
