module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Formalization.Claims.UniversalPatternFormation
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.UniversalPatternFormation.Models.Sequential
public import MobilityMatters.Survey.UniversalPatternFormation.Models.Assumptions.Sequential

@[expose] public section


/-!
# The models of the variants of the family `universal-pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.universal_pattern_formation.assumptions_<variant>`).

The goal of the family is from any start, the robots form the set pattern of
the instance, of 2 to n points (the set of occupied points is similar to it),
and stop ([Flocchini2026Universal], §2.3, UPF*). The assembler of the model
`MobilityMatters.Assemble.Plane` reads it from
`MobilityMatters/Survey/UniversalPatternFormation/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `sequential` | `model_sequential` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.UniversalPatternFormation.Models

end MobilityMatters.Survey.UniversalPatternFormation.Models
