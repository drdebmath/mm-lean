module

public import MobilityMatters.Assemble.BroadcastAgents
public import MobilityMatters.Formalization.Claims.BroadcastAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BroadcastAgents.Models.Common
public import MobilityMatters.Survey.BroadcastAgents.Models.Static
public import MobilityMatters.Survey.BroadcastAgents.Models.Dynamic
public import MobilityMatters.Survey.BroadcastAgents.Models.DynamicRing
public import MobilityMatters.Survey.BroadcastAgents.Models.DynamicComplete
public import MobilityMatters.Survey.BroadcastAgents.Models.DynamicBipartite
public import MobilityMatters.Survey.BroadcastAgents.Models.DynamicHypercube
public import MobilityMatters.Survey.BroadcastAgents.Models.DynamicGrid
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.Static
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.Dynamic
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicRing
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicComplete
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicBipartite
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicHypercube
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicGrid

@[expose] public section


/-!
# The models of the variants of the family `broadcast-agents`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.broadcast_agents.assumptions_<variant>`).

The goal of the family is against every admissible adversary (a connected
spanning subgraph of the graph in every round, the graph itself when it is
static), some round has every agent holding the message ([Das2026Broadcast],
§2). The assembler of the model `MobilityMatters.Assemble.BroadcastAgents`
reads it from `MobilityMatters/Assemble/BroadcastAgents.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `static` | `model_static` |
| `dynamic` | `model_dynamic` |
| `dynamic-ring` | `model_dynamic_ring` |
| `dynamic-complete` | `model_dynamic_complete` |
| `dynamic-bipartite` | `model_dynamic_bipartite` |
| `dynamic-hypercube` | `model_dynamic_hypercube` |
| `dynamic-grid` | `model_dynamic_grid` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.BroadcastAgents.Models

end MobilityMatters.Survey.BroadcastAgents.Models
