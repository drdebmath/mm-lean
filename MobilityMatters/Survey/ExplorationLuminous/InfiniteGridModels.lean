module

public import MobilityMatters.Assemble.LuminousInfGrid
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.InftriFsyncVisit
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.InftriFsyncVisitPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.InftriObliviousFsyncVisitPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.InfhexFsyncVisit
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.InfhexFsyncVisitPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.InfhexObliviousFsyncVisitPhi3

@[expose] public section

/-!
# The models of the infinite-grid variants of `exploration-luminous`

The six variants on the infinite triangular and hexagonal grids, over the engine
`Assemble/LuminousInfGrid.lean` (hub task 3291; source contract: hub task 2492).
`scripts/formalize.py` binds the rows to these models (`HAND_WRITTEN_BINDINGS`).

| Source | Lean name | Status |
|---|---|---|
| the models ([Babicky2026Infinite] Sect. 2, pp. 4-6; [Das2025Infinite] p. 2) | `model_<variant>` | DEFINED |
| the survey's assumptions of the variant | `model_<variant>_assumptions` | PROVED |

## Conventions

* The goal is that every node is visited and that no reachable configuration allows a collision.
* The visibility radius is 1 where the variant's name has no `phi`; the survey records it in the
  title only.  The robots are opaque, also for [Das2025Infinite].
* On the hexagonal grid the adversary uses the frames that map the neighbours of the robot's node to
  the neighbours of the origin.
* An oblivious robot has one colour.  Time and memory are not measured.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.InfiniteGridModels

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousInfGrid

/-- The model of the variant `inftri_fsync_visit`. -/
noncomputable def model_inftri_fsync_visit : Model :=
  paperModel Claims.exploration_luminous.assumptions_inftri_fsync_visit .tri 1 false

theorem model_inftri_fsync_visit_assumptions :
    model_inftri_fsync_visit.assumptions = Claims.exploration_luminous.assumptions_inftri_fsync_visit := rfl

/-- The model of the variant `inftri_fsync_visit_phi2`. -/
noncomputable def model_inftri_fsync_visit_phi2 : Model :=
  paperModel Claims.exploration_luminous.assumptions_inftri_fsync_visit_phi2 .tri 2 false

theorem model_inftri_fsync_visit_phi2_assumptions :
    model_inftri_fsync_visit_phi2.assumptions = Claims.exploration_luminous.assumptions_inftri_fsync_visit_phi2 := rfl

/-- The model of the variant `inftri_oblivious_fsync_visit_phi2`. -/
noncomputable def model_inftri_oblivious_fsync_visit_phi2 : Model :=
  paperModel Claims.exploration_luminous.assumptions_inftri_oblivious_fsync_visit_phi2 .tri 2 true

theorem model_inftri_oblivious_fsync_visit_phi2_assumptions :
    model_inftri_oblivious_fsync_visit_phi2.assumptions = Claims.exploration_luminous.assumptions_inftri_oblivious_fsync_visit_phi2 := rfl

/-- The model of the variant `infhex_fsync_visit`. -/
noncomputable def model_infhex_fsync_visit : Model :=
  paperModel Claims.exploration_luminous.assumptions_infhex_fsync_visit .hex 1 false

theorem model_infhex_fsync_visit_assumptions :
    model_infhex_fsync_visit.assumptions = Claims.exploration_luminous.assumptions_infhex_fsync_visit := rfl

/-- The model of the variant `infhex_fsync_visit_phi2`. -/
noncomputable def model_infhex_fsync_visit_phi2 : Model :=
  paperModel Claims.exploration_luminous.assumptions_infhex_fsync_visit_phi2 .hex 2 false

theorem model_infhex_fsync_visit_phi2_assumptions :
    model_infhex_fsync_visit_phi2.assumptions = Claims.exploration_luminous.assumptions_infhex_fsync_visit_phi2 := rfl

/-- The model of the variant `infhex_oblivious_fsync_visit_phi3`. -/
noncomputable def model_infhex_oblivious_fsync_visit_phi3 : Model :=
  paperModel Claims.exploration_luminous.assumptions_infhex_oblivious_fsync_visit_phi3 .hex 3 true

theorem model_infhex_oblivious_fsync_visit_phi3_assumptions :
    model_infhex_oblivious_fsync_visit_phi3.assumptions = Claims.exploration_luminous.assumptions_infhex_oblivious_fsync_visit_phi3 := rfl

end MobilityMatters.Survey.ExplorationLuminous.InfiniteGridModels
