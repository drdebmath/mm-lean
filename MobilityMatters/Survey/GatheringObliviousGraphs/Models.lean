module

public import MobilityMatters.Assemble.ObliviousGraphGatheringTeam
public import MobilityMatters.Assemble.ObliviousCompleteGathering
public import MobilityMatters.Assemble.ObliviousGraphGatheringNVT
public import MobilityMatters.Assemble.ObliviousGridGathering
public import MobilityMatters.Assemble.ObliviousHypercubeGathering
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.RingRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.RingRrDistinct
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.RingSequential
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.RingSsyncBlind
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.NonVertexTransitiveRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.InfiniteGridRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.CompleteRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.CompleteFsyncStrong
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.RingRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.RingRrDistinct
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.RingSequential
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.RingSsyncBlind
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.NonVertexTransitiveRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.InfiniteGridRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.CompleteRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.CompleteFsyncStrong

@[expose] public section


/-!
# The models of the variants of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.gathering_oblivious_graphs.assumptions_<variant>`).

The goal of the family is from some round on, every robot stands on one node,
for good ([Klasing2008Ring], [Navarra2025Oblivious]). The assembler of the
model `MobilityMatters.Assemble.ObliviousGraphGathering` reads it from
`MobilityMatters/Survey/GatheringObliviousGraphs/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `ring-rr` | `model_ring_rr` |
| `ring-rr-distinct` | `model_ring_rr_distinct` |
| `ring-sequential` | `model_ring_sequential` |
| `ring-ssync-blind` | `model_ring_ssync_blind` |
| `ring-async-weak` | **none**: the assembler has no value `async` for the axis `scheduler` |
| `non-vertex-transitive-rr` | `model_non_vertex_transitive_rr` |
| `hypercube-rr` | `model_hypercube_rr` |
| `infinite-grid-rr` | `model_infinite_grid_rr` |
| `grid-async-blind` | **none**: the assembler has no value `finite-grid` for the axis `network`; the assembler has no value `async` for the axis `scheduler` |
| `tree-async-blind` | **none**: the assembler has no value `tree` for the axis `network`; the assembler has no value `async` for the axis `scheduler` |
| `complete-rr` | `model_complete_rr` |
| `complete-fsync-strong` | `model_complete_fsync_strong` |

The variants with **no** model, and why:

* `ring-async-weak`: the assembler has no value `async` for the axis
`scheduler`.
* `grid-async-blind`: the assembler has no value `finite-grid` for the axis
`network`; the assembler has no value `async` for the axis `scheduler`.
* `tree-async-blind`: the assembler has no value `tree` for the axis
`network`; the assembler has no value `async` for the axis `scheduler`.

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
