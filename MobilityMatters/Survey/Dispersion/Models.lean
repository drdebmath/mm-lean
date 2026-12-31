module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.DirectedAgents
public import MobilityMatters.Formalization.Claims.Dispersion
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Dispersion.Models.Common
public import MobilityMatters.Survey.Dispersion.Models.Base
public import MobilityMatters.Survey.Dispersion.Models.Rooted
public import MobilityMatters.Survey.Dispersion.Models.Async
public import MobilityMatters.Survey.Dispersion.Models.Global
public import MobilityMatters.Survey.Dispersion.Models.Ring
public import MobilityMatters.Survey.Dispersion.Models.Tree
public import MobilityMatters.Survey.Dispersion.Models.TreeRooted
public import MobilityMatters.Survey.Dispersion.Models.Grid
public import MobilityMatters.Survey.Dispersion.Models.GridOriented
public import MobilityMatters.Survey.Dispersion.Models.Directed
public import MobilityMatters.Survey.Dispersion.Models.DirectedHop
public import MobilityMatters.Survey.Dispersion.Models.Dynamic
public import MobilityMatters.Survey.Dispersion.Models.DynamicGlobal
public import MobilityMatters.Survey.Dispersion.Models.DynamicRing
public import MobilityMatters.Survey.Dispersion.Models.Crash
public import MobilityMatters.Survey.Dispersion.Models.CrashGrid
public import MobilityMatters.Survey.Dispersion.Models.CrashGridOriented
public import MobilityMatters.Survey.Dispersion.Models.Byzantine
public import MobilityMatters.Survey.Dispersion.Models.ByzantineRing
public import MobilityMatters.Survey.Dispersion.Models.ByzantineGrid
public import MobilityMatters.Survey.Dispersion.Models.StrongByzantine
public import MobilityMatters.Survey.Dispersion.Models.Silent
public import MobilityMatters.Survey.Dispersion.Models.SilentRing
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Base
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Rooted
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Async
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Global
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Ring
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Tree
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.TreeRooted
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Grid
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.GridOriented
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Directed
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DirectedHop
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Dynamic
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DynamicGlobal
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DynamicRing
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Crash
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.CrashGrid
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.CrashGridOriented
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Byzantine
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.ByzantineRing
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.ByzantineGrid
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.StrongByzantine
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Silent
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.SilentRing

@[expose] public section


/-!
# The models of the variants of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.dispersion.assumptions_<variant>`).

The goal of the family is the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/Dispersion/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `base` | `model_base` |
| `rooted` | `model_rooted` |
| `async` | `model_async` |
| `global` | `model_global` |
| `more-agents` | **none**: the value `randomized` of the axis `algorithm` is not implemented: the graph-agent engine has no random source; a randomized algorithm would be read as a deterministic one (defect queue item 38) |
| `ring` | `model_ring` |
| `tree` | `model_tree` |
| `tree-rooted` | `model_tree_rooted` |
| `grid` | `model_grid` |
| `grid-oriented` | `model_grid_oriented` |
| `directed` | `model_directed` |
| `directed-hop` | `model_directed_hop` |
| `dynamic` | `model_dynamic` |
| `dynamic-global` | `model_dynamic_global` |
| `dynamic-ring` | `model_dynamic_ring` |
| `anonymous-randomized` | **none**: the value `randomized` of the axis `algorithm` is not implemented: the graph-agent engine has no random source; a randomized algorithm would be read as a deterministic one (defect queue item 38) |
| `crash` | `model_crash` |
| `crash-grid` | `model_crash_grid` |
| `crash-grid-oriented` | `model_crash_grid_oriented` |
| `byzantine` | `model_byzantine` |
| `byzantine-ring` | `model_byzantine_ring` |
| `byzantine-grid` | `model_byzantine_grid` |
| `strong-byzantine` | `model_strong_byzantine` |
| `silent` | `model_silent` |
| `silent-ring` | `model_silent_ring` |

The variants with **no** model, and why:

* `more-agents`: the value `randomized` of the axis `algorithm` is not
implemented: the graph-agent engine has no random source; a randomized
algorithm would be read as a deterministic one (defect queue item 38).
* `anonymous-randomized`: the value `randomized` of the axis `algorithm` is
not implemented: the graph-agent engine has no random source; a randomized
algorithm would be read as a deterministic one (defect queue item 38).

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.Dispersion.Models

end MobilityMatters.Survey.Dispersion.Models
