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
# The model of the variant `ring_ssync_blind` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- The **axes** of the variant "Rings, SSYNC, no multiplicity detection" of
the family `gathering-oblivious-graphs`, as the survey records them:
`direction = undirected`, `dynamics = static`, `faults = none`,
`initial = dispersed`, `multiplicity = none`, `network = ring`,
`scheduler = ssync`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_ring_ssync_blind : GatherAxes where
  direction := .undirected
  dynamics := .static
  faults := .none
  initial := .dispersed
  multiplicity := .none
  network := .ring
  order := .arbitrary
  scheduler := .ssync

/-- The **model** of the variant "Rings, SSYNC, no multiplicity detection" of
the family `gathering-oblivious-graphs`: from some round on, every robot
stands on one node, for good ([Klasing2008Ring], [Navarra2025Oblivious]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over. -/
noncomputable def model_ring_ssync_blind : Model :=
  assembleT axes_ring_ssync_blind familyGoal

/-- The team belongs to the instance. -/
theorem model_ring_ssync_blind_teamAt (u : model_ring_ssync_blind.Algo) (w : model_ring_ssync_blind.World) :
    model_ring_ssync_blind.teamAt u w = model_ring_ssync_blind.team w := by
  exact assembleT_teamAt axes_ring_ssync_blind familyGoal u w

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
