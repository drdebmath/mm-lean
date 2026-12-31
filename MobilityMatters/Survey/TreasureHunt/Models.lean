module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.TreasureHunt
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.TreasureHunt.Models.Common
public import MobilityMatters.Survey.TreasureHunt.Models.Finite
public import MobilityMatters.Survey.TreasureHunt.Models.InfiniteDegrees
public import MobilityMatters.Survey.TreasureHunt.Models.Labelled
public import MobilityMatters.Survey.TreasureHunt.Models.Advice
public import MobilityMatters.Survey.TreasureHunt.Models.Dynamic
public import MobilityMatters.Survey.TreasureHunt.Models.Assumptions.Finite
public import MobilityMatters.Survey.TreasureHunt.Models.Assumptions.InfiniteDegrees
public import MobilityMatters.Survey.TreasureHunt.Models.Assumptions.Labelled
public import MobilityMatters.Survey.TreasureHunt.Models.Assumptions.Advice
public import MobilityMatters.Survey.TreasureHunt.Models.Assumptions.Dynamic

@[expose] public section


/-!
# The models of the variants of the family `treasure-hunt`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.treasure_hunt.assumptions_<variant>`).

The goal of the family is the hunter reaches the treasure
([TaShma2014Deterministic]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/TreasureHunt/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `finite` | `model_finite` |
| `infinite-degrees` | `model_infinite_degrees` |
| `labelled` | `model_labelled` |
| `advice` | `model_advice` |
| `pebbles` | **none**: the value `pebbles` of the axis `help` is not implemented: the graph-agent engine has no pebbles to drop (defect queue item 38) |
| `dynamic` | `model_dynamic` |
| `line-pebbles` | **none**: the assembler has no value `path` for the axis `topology`; the value `finite` of the axis `agent-memory` is not implemented: the graph-agent engine's programs may keep an unbounded register (`usesReg`); a finite-state agent with a bound K independent of the graph is not modelled; the value `pebbles` of the axis `markers` is not implemented: the graph-agent engine has no pebbles: the view has no slot for a marker, so the agents could not mark nodes (defect queue item 38) |

The variants with **no** model, and why:

* `pebbles`: the value `pebbles` of the axis `help` is not implemented: the
graph-agent engine has no pebbles to drop (defect queue item 38).
* `line-pebbles`: the assembler has no value `path` for the axis `topology`;
the value `finite` of the axis `agent-memory` is not implemented: the
graph-agent engine's programs may keep an unbounded register (`usesReg`); a
finite-state agent with a bound K independent of the graph is not modelled;
the value `pebbles` of the axis `markers` is not implemented: the
graph-agent engine has no pebbles: the view has no slot for a marker, so the
agents could not mark nodes (defect queue item 38).

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.TreasureHunt.Models

end MobilityMatters.Survey.TreasureHunt.Models
