module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.Rendezvous
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Rendezvous.Models.Common
public import MobilityMatters.Survey.Rendezvous.Models.Labelled
public import MobilityMatters.Survey.Rendezvous.Models.LabelledTrees
public import MobilityMatters.Survey.Rendezvous.Models.LabelledInfiniteTrees
public import MobilityMatters.Survey.Rendezvous.Models.LabelledInfiniteTreesSimultaneous
public import MobilityMatters.Survey.Rendezvous.Models.LabelledRingsSimultaneous
public import MobilityMatters.Survey.Rendezvous.Models.InfiniteDegrees
public import MobilityMatters.Survey.Rendezvous.Models.Anonymous
public import MobilityMatters.Survey.Rendezvous.Models.AnonymousTreesSimultaneous
public import MobilityMatters.Survey.Rendezvous.Models.Async
public import MobilityMatters.Survey.Rendezvous.Models.AsyncAnonymous
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Labelled
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.LabelledTrees
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.LabelledInfiniteTrees
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.LabelledInfiniteTreesSimultaneous
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.LabelledRingsSimultaneous
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.InfiniteDegrees
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Anonymous
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.AnonymousTreesSimultaneous
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Async
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.AsyncAnonymous

@[expose] public section


/-!
# The models of the variants of the family `rendezvous`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.rendezvous.assumptions_<variant>`).

The goal of the family is two agents of the team meet
([Dessmark2006Deterministic]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/Rendezvous/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `labelled` | `model_labelled` |
| `labelled-trees` | `model_labelled_trees` |
| `labelled-infinite-trees` | `model_labelled_infinite_trees` |
| `labelled-infinite-trees-simultaneous` | `model_labelled_infinite_trees_simultaneous` |
| `labelled-rings-simultaneous` | `model_labelled_rings_simultaneous` |
| `node-labels-paths` | **none**: the assembler does not write down the axis `node-ids` |
| `infinite-degrees` | `model_infinite_degrees` |
| `anonymous` | `model_anonymous` |
| `anonymous-trees-simultaneous` | `model_anonymous_trees_simultaneous` |
| `async` | `model_async` |
| `async-anonymous` | `model_async_anonymous` |

The variants with **no** model, and why:

* `node-labels-paths`: the assembler does not write down the axis
`node-ids`.

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.Rendezvous.Models

end MobilityMatters.Survey.Rendezvous.Models
