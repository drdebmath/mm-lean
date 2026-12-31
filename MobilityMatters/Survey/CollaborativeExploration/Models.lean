module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.CollaborativeExploration
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollaborativeExploration.Models.Common
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeSilent
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeAsyncGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeNAgents
public import MobilityMatters.Survey.CollaborativeExploration.Models.GraphsGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeLocal
public import MobilityMatters.Survey.CollaborativeExploration.Models.AnonymousNAgents
public import MobilityMatters.Survey.CollaborativeExploration.Models.AnonymousSmallTeam
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeSilent
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeAsyncGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeNAgents
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.GraphsGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.LargeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.LargeLocal
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.AnonymousNAgents
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.AnonymousSmallTeam

@[expose] public section


/-!
# The models of the variants of the family `collaborative-exploration`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.collaborative_exploration.assumptions_<variant>`).

The goal of the family is a team of agents visits every node of the graph
([Fraigniaud2006Collective]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/CollaborativeExploration/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `tree-global` | `model_tree_global` |
| `tree-whiteboards` | **none**: the value `whiteboard` of the axis `node-memory` is not implemented: the graph-agent engine's whiteboard is written by the adversary and read-only for the agents, no more than `none` (defect queue item 38) |
| `tree-silent` | `model_tree_silent` |
| `tree-async-global` | `model_tree_async_global` |
| `tree-async-whiteboards` | **none**: the value `whiteboard` of the axis `node-memory` is not implemented: the graph-agent engine's whiteboard is written by the adversary and read-only for the agents, no more than `none` (defect queue item 38) |
| `tree-n-agents` | `model_tree_n_agents` |
| `graphs-global` | `model_graphs_global` |
| `large-global` | `model_large_global` |
| `large-local` | `model_large_local` |
| `anonymous-n-agents` | `model_anonymous_n_agents` |
| `anonymous-small-team` | `model_anonymous_small_team` |
| `connected` | **none**: the assembler has no value `connected` for the axis `connectivity` |

The variants with **no** model, and why:

* `tree-whiteboards`: the value `whiteboard` of the axis `node-memory` is
not implemented: the graph-agent engine's whiteboard is written by the
adversary and read-only for the agents, no more than `none` (defect queue
item 38).
* `tree-async-whiteboards`: the value `whiteboard` of the axis `node-memory`
is not implemented: the graph-agent engine's whiteboard is written by the
adversary and read-only for the agents, no more than `none` (defect queue
item 38).
* `connected`: the assembler has no value `connected` for the axis
`connectivity`.

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.CollaborativeExploration.Models

end MobilityMatters.Survey.CollaborativeExploration.Models
