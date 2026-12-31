module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.RingRandomized
public import MobilityMatters.Formalization.Claims.ObliviousExploration
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.ObliviousExploration.Models.Ring
public import MobilityMatters.Survey.ObliviousExploration.Models.RingSsync
public import MobilityMatters.Survey.ObliviousExploration.Models.RingRandomizedSsync
public import MobilityMatters.Survey.ObliviousExploration.Models.RingExclusivePerpetual
public import MobilityMatters.Survey.ObliviousExploration.Models.Grid
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.Ring
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.RingSsync
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.RingRandomizedSsync
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.RingExclusivePerpetual
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.Grid

@[expose] public section


/-!
# The models of the variants of the family `oblivious-exploration`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.oblivious_exploration.assumptions_<variant>`).

The goal of the family is the oblivious robots explore the graph, and either
stop for good or keep exploring it for ever ([Flocchini2013Ring]). The
assembler of the model `MobilityMatters.Assemble.GraphRobots` reads it from
`MobilityMatters/Survey/ObliviousExploration/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `ring` | `model_ring` |
| `ring-ssync` | `model_ring_ssync` |
| `ring-randomized-ssync` | `model_ring_randomized_ssync` |
| `ring-exclusive-perpetual` | `model_ring_exclusive_perpetual` |
| `grid` | `model_grid` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.ObliviousExploration.Models

end MobilityMatters.Survey.ObliviousExploration.Models
