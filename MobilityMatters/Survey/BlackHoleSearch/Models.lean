module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Assemble.BlackHoleDynamic
public import MobilityMatters.Formalization.Claims.BlackHoleSearch
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BlackHoleSearch.Models.Common
public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncWhiteboards
public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncRing
public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncSod
public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncMap
public import MobilityMatters.Survey.BlackHoleSearch.Models.TokensMap
public import MobilityMatters.Survey.BlackHoleSearch.Models.Tokens
public import MobilityMatters.Survey.BlackHoleSearch.Models.SyncMap
public import MobilityMatters.Survey.BlackHoleSearch.Models.DynamicRing
public import MobilityMatters.Survey.BlackHoleSearch.Models.DynamicWhiteboards
public import MobilityMatters.Survey.BlackHoleSearch.Models.EmergingRingSync
public import MobilityMatters.Survey.BlackHoleSearch.Models.EmergingSync
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.AsyncWhiteboards
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.AsyncRing
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.AsyncSod
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.AsyncMap
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.TokensMap
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.Tokens
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.SyncMap
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.DynamicRing
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.DynamicWhiteboards
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.EmergingRingSync
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.EmergingSync

@[expose] public section


/-!
# The models of the variants of the family `black-hole-search`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.black_hole_search.assumptions_<variant>`).

The goal of the family is starting at a safe home base, some agent survives
and every survivor terminates reporting a path to the black hole, or, for
asynchronous agents that know only $n$ on arbitrary graphs, a walk that avoids
the black hole and passes through every other node, in every fair asynchronous
execution, wherever the black hole is ([Dobrev2006Searching], §2.1;
`BlackHoleModel.Solved`, `BlackHoleModel.SolvedCover`; [Dobrev2013Tokens],
§2). The assembler of the model `MobilityMatters.Assemble.BlackHole` reads it
from `MobilityMatters/Survey/BlackHoleSearch/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `async-whiteboards` | `model_async_whiteboards` |
| `async-ring` | `model_async_ring` |
| `async-sod` | `model_async_sod` |
| `async-map` | `model_async_map` |
| `tokens-map` | `model_tokens_map` |
| `tokens` | `model_tokens` |
| `sync-map` | `model_sync_map` |
| `dynamic-ring` | `model_dynamic_ring` |
| `dynamic-whiteboards` | `model_dynamic_whiteboards` |
| `byzantine` | **none**: the assembler has no value `weak-byzantine` for the axis `faults` |
| `byzantine-whiteboards` | **none**: the assembler has no value `weak-byzantine` for the axis `faults` |
| `emerging-ring-sync` | `model_emerging_ring_sync` |
| `emerging-ring-async` | **none**: the assembler has no asynchronous semantics for an `eventual` black hole (agents that see each other at a node, [Bonnet2026Searching] §2), only the synchronous one |
| `emerging-sync` | `model_emerging_sync` |

The variants with **no** model, and why:

* `byzantine`: the assembler has no value `weak-byzantine` for the axis
`faults`.
* `byzantine-whiteboards`: the assembler has no value `weak-byzantine` for
the axis `faults`.
* `emerging-ring-async`: the assembler has no asynchronous semantics for an
`eventual` black hole (agents that see each other at a node,
[Bonnet2026Searching] §2), only the synchronous one.

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.BlackHoleSearch.Models

end MobilityMatters.Survey.BlackHoleSearch.Models
