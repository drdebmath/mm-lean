module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Formalization.Claims.CollisionFreeExploration
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Common
public import MobilityMatters.Survey.CollisionFreeExploration.Models.MapTrees
public import MobilityMatters.Survey.CollisionFreeExploration.Models.MapGraphs
public import MobilityMatters.Survey.CollisionFreeExploration.Models.LabelledTrees
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Labelled
public import MobilityMatters.Survey.CollisionFreeExploration.Models.AnonymousNoBound
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoRadius2
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoRadius1
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresence
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresencePebbles
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresencePebblesBipartite
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.MapTrees
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.MapGraphs
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.LabelledTrees
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.Labelled
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.AnonymousNoBound
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoRadius2
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoRadius1
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoPresence
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoPresencePebbles
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoPresencePebblesBipartite

@[expose] public section


/-!
# The models of the variants of the family `collision-free-exploration`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.collision_free_exploration.assumptions_<variant>`).

The goal of the family is every agent (or the team) visits every node and
every agent stops, and no two agents are ever on one node
([Czyzowicz2017Collisionfree], [Bhagat2025Deterministic]). The assembler of
the model `MobilityMatters.Assemble.CollisionFree` reads it from
`MobilityMatters/Assemble/CollisionFree.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `map-trees` | `model_map_trees` |
| `map-graphs` | `model_map_graphs` |
| `labelled-trees` | `model_labelled_trees` |
| `labelled` | `model_labelled` |
| `anonymous-no-bound` | `model_anonymous_no_bound` |
| `two-radius-2` | `model_two_radius_2` |
| `two-radius-1` | `model_two_radius_1` |
| `two-presence` | `model_two_presence` |
| `two-presence-pebbles` | `model_two_presence_pebbles` |
| `two-presence-pebbles-bipartite` | `model_two_presence_pebbles_bipartite` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.CollisionFreeExploration.Models

end MobilityMatters.Survey.CollisionFreeExploration.Models
