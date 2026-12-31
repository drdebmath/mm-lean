module

public import MobilityMatters.Assemble.ObliviousGraphGatheringTeam
public import MobilityMatters.Assemble.ObliviousCompleteGathering
public import MobilityMatters.Assemble.ObliviousGraphGatheringNVT
public import MobilityMatters.Assemble.ObliviousGridGathering
public import MobilityMatters.Assemble.ObliviousHypercubeGathering
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The model of the variant `ring_sequential` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- The **axes** of the variant "Rings, sequential scheduler, no multiplicity
detection" of the family `gathering-oblivious-graphs`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = none`,
`initial = arbitrary`, `multiplicity = none`, `network = ring`,
`scheduler = sequential`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_ring_sequential : GatherAxes where
  direction := .undirected
  dynamics := .static
  faults := .none
  initial := .arbitrary
  multiplicity := .none
  network := .ring
  order := .arbitrary
  scheduler := .sequential

/-- The **model** of the variant "Rings, sequential scheduler, no multiplicity
detection" of the family `gathering-oblivious-graphs`: from some round on,
every robot stands on one node, for good ([Klasing2008Ring],
[Navarra2025Oblivious]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over. -/
-- The instances the sources exclude are removed (`Model.excluding
-- startNotGathered`): a start that is already gathered is not an instance
-- ([Navarra2025Oblivious] Theorems III.1-III.2 argue from non-gathered starts;
-- the idle program solves a gathered one).
noncomputable def model_ring_sequential : Model :=
  (assembleT axes_ring_sequential familyGoal).excluding startNotGathered

/-- The team belongs to the instance. -/
theorem model_ring_sequential_teamAt (u : model_ring_sequential.Algo) (w : model_ring_sequential.World) :
    model_ring_sequential.teamAt u w = model_ring_sequential.team w := by
  exact assembleT_teamAt axes_ring_sequential familyGoal u w

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
