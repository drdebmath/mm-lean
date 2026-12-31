module

public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.LightsFsyncChirality

@[expose] public section

/-!
# The rows of the variant `lights_fsync_chirality` of the family `mutual-visibility`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.mutual_visibility

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- `obligation_Vaidyanathan2015Log_lights_fsync_chirality_0` at the variant's model `model_lights_fsync_chirality`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Vaidyanathan2015Log_lights_fsync_chirality_0_at_model : Prop :=
  obligation_Vaidyanathan2015Log_lights_fsync_chirality_0 (M := model_lights_fsync_chirality) (hassumptions := model_lights_fsync_chirality_assumptions)

theorem obligation_Vaidyanathan2015Log_lights_fsync_chirality_0_at_model_iff : obligation_Vaidyanathan2015Log_lights_fsync_chirality_0_at_model ↔
    obligation_Vaidyanathan2015Log_lights_fsync_chirality_0 (M := model_lights_fsync_chirality) (hassumptions := model_lights_fsync_chirality_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_lights_fsync_chirality` at the variant's model `model_lights_fsync_chirality`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_lights_fsync_chirality_at_model : Prop :=
  obligation_optimal_colours_lights_fsync_chirality (M := model_lights_fsync_chirality) (hassumptions := model_lights_fsync_chirality_assumptions)

theorem obligation_optimal_colours_lights_fsync_chirality_at_model_iff : obligation_optimal_colours_lights_fsync_chirality_at_model ↔
    obligation_optimal_colours_lights_fsync_chirality (M := model_lights_fsync_chirality) (hassumptions := model_lights_fsync_chirality_assumptions) :=
  Iff.rfl

end Claims.mutual_visibility
