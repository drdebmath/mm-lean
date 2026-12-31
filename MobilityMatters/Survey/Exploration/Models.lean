module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.DynamicRingInterval
public import MobilityMatters.Formalization.Claims.Exploration
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Exploration.Models.Common
public import MobilityMatters.Survey.Exploration.Models.Perpetual
public import MobilityMatters.Survey.Exploration.Models.Stop
public import MobilityMatters.Survey.Exploration.Models.KnownN
public import MobilityMatters.Survey.Exploration.Models.TreesPerpetual
public import MobilityMatters.Survey.Exploration.Models.TreesStop
public import MobilityMatters.Survey.Exploration.Models.TreesReturn
public import MobilityMatters.Survey.Exploration.Models.DesignerPorts
public import MobilityMatters.Survey.Exploration.Models.DirectedLabelled
public import MobilityMatters.Survey.Exploration.Models.DynamicRing
public import MobilityMatters.Survey.Exploration.Models.DynamicLabelled
public import MobilityMatters.Survey.Exploration.Models.Assumptions.Perpetual
public import MobilityMatters.Survey.Exploration.Models.Assumptions.Stop
public import MobilityMatters.Survey.Exploration.Models.Assumptions.KnownN
public import MobilityMatters.Survey.Exploration.Models.Assumptions.TreesPerpetual
public import MobilityMatters.Survey.Exploration.Models.Assumptions.TreesStop
public import MobilityMatters.Survey.Exploration.Models.Assumptions.TreesReturn
public import MobilityMatters.Survey.Exploration.Models.Assumptions.DesignerPorts
public import MobilityMatters.Survey.Exploration.Models.Assumptions.DirectedLabelled
public import MobilityMatters.Survey.Exploration.Models.Assumptions.DynamicRing
public import MobilityMatters.Survey.Exploration.Models.Assumptions.DynamicLabelled

@[expose] public section


/-!
# The models of the variants of the family `exploration`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.exploration.assumptions_<variant>`).

The goal of the family is a lone agent visits every node, and stops, returns,
or keeps going ([Fraigniaud2005Automaton]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/Exploration/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `perpetual` | `model_perpetual` |
| `stop` | `model_stop` |
| `known-n` | `model_known_n` |
| `randomized` | **none**: the value `randomized` of the axis `algorithm` is not implemented: the graph-agent engine has no random source; a randomized algorithm would be read as a deterministic one (defect queue item 38) |
| `one-pebble` | **none**: the value `one-pebble` of the axis `markers` is not implemented: the graph-agent engine has no pebble: the view has no slot for a marker, so the agent could not mark a node (defect queue item 38) |
| `pebbles` | **none**: the value `pebbles` of the axis `markers` is not implemented: the graph-agent engine has no pebbles: the view has no slot for a marker, so the agents could not mark nodes (defect queue item 38) |
| `memoryless-pebbles` | **none**: the value `pebbles` of the axis `markers` is not implemented: the graph-agent engine has no pebbles: the view has no slot for a marker, so the agents could not mark nodes (defect queue item 38) |
| `trees-perpetual` | `model_trees_perpetual` |
| `trees-stop` | `model_trees_stop` |
| `trees-return` | `model_trees_return` |
| `designer-labels` | **none**: the value `labels` of the axis `advice` is not implemented: the graph-agent engine gives no advice: the designer's node labels would not be seen (defect queue item 38) |
| `designer-ports` | `model_designer_ports` |
| `directed-pebble` | **none**: the value `one-pebble` of the axis `markers` is not implemented: the graph-agent engine has no pebble: the view has no slot for a marker, so the agent could not mark a node (defect queue item 38) |
| `directed-pebble-known-n` | **none**: the value `one-pebble` of the axis `markers` is not implemented: the graph-agent engine has no pebble: the view has no slot for a marker, so the agent could not mark a node (defect queue item 38) |
| `directed-labelled` | `model_directed_labelled` |
| `dynamic-ring` | `model_dynamic_ring` |
| `temporal-offline` | **none**: the value `map` of the axis `knowledge` is not implemented: the graph-agent engine gives the agent no map (the value would be read as `none`) (defect queue item 38) |
| `dynamic-labelled` | `model_dynamic_labelled` |

The variants with **no** model, and why:

* `randomized`: the value `randomized` of the axis `algorithm` is not
implemented: the graph-agent engine has no random source; a randomized
algorithm would be read as a deterministic one (defect queue item 38).
* `one-pebble`: the value `one-pebble` of the axis `markers` is not
implemented: the graph-agent engine has no pebble: the view has no slot for
a marker, so the agent could not mark a node (defect queue item 38).
* `pebbles`: the value `pebbles` of the axis `markers` is not implemented:
the graph-agent engine has no pebbles: the view has no slot for a marker, so
the agents could not mark nodes (defect queue item 38).
* `memoryless-pebbles`: the value `pebbles` of the axis `markers` is not
implemented: the graph-agent engine has no pebbles: the view has no slot for
a marker, so the agents could not mark nodes (defect queue item 38).
* `designer-labels`: the value `labels` of the axis `advice` is not
implemented: the graph-agent engine gives no advice: the designer's node
labels would not be seen (defect queue item 38).
* `directed-pebble`: the value `one-pebble` of the axis `markers` is not
implemented: the graph-agent engine has no pebble: the view has no slot for
a marker, so the agent could not mark a node (defect queue item 38).
* `directed-pebble-known-n`: the value `one-pebble` of the axis `markers` is
not implemented: the graph-agent engine has no pebble: the view has no slot
for a marker, so the agent could not mark a node (defect queue item 38).
* `temporal-offline`: the value `map` of the axis `knowledge` is not
implemented: the graph-agent engine gives the agent no map (the value would
be read as `none` ) (defect queue item 38).

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.Exploration.Models

end MobilityMatters.Survey.Exploration.Models
