module

public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.OpaqueLightsFsync

@[expose] public section

/-!
# The rows of the variant `opaque_lights_fsync` of the family `uniform-circle-formation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.uniform_circle_formation

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- `obligation_Feletti2018Opaque_opaque_lights_fsync_0` at the variant's model `model_opaque_lights_fsync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Feletti2018Opaque_opaque_lights_fsync_0_at_model : Prop :=
  obligation_Feletti2018Opaque_opaque_lights_fsync_0 (M := model_opaque_lights_fsync) (hassumptions := model_opaque_lights_fsync_assumptions)

theorem obligation_Feletti2018Opaque_opaque_lights_fsync_0_at_model_iff : obligation_Feletti2018Opaque_opaque_lights_fsync_0_at_model ↔
    obligation_Feletti2018Opaque_opaque_lights_fsync_0 (M := model_opaque_lights_fsync) (hassumptions := model_opaque_lights_fsync_assumptions) :=
  Iff.rfl

/-- `obligation_Feletti2023Schedulers_opaque_lights_fsync_1` at the variant's model `model_opaque_lights_fsync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Feletti2023Schedulers_opaque_lights_fsync_1_at_model : Prop :=
  obligation_Feletti2023Schedulers_opaque_lights_fsync_1 (M := model_opaque_lights_fsync) (hassumptions := model_opaque_lights_fsync_assumptions)

theorem obligation_Feletti2023Schedulers_opaque_lights_fsync_1_at_model_iff : obligation_Feletti2023Schedulers_opaque_lights_fsync_1_at_model ↔
    obligation_Feletti2023Schedulers_opaque_lights_fsync_1 (M := model_opaque_lights_fsync) (hassumptions := model_opaque_lights_fsync_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_opaque_lights_fsync` at the variant's model `model_opaque_lights_fsync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_opaque_lights_fsync_at_model : Prop :=
  obligation_optimal_colours_opaque_lights_fsync (M := model_opaque_lights_fsync) (hassumptions := model_opaque_lights_fsync_assumptions)

theorem obligation_optimal_colours_opaque_lights_fsync_at_model_iff : obligation_optimal_colours_opaque_lights_fsync_at_model ↔
    obligation_optimal_colours_opaque_lights_fsync (M := model_opaque_lights_fsync) (hassumptions := model_opaque_lights_fsync_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_opaque_lights_fsync` at the variant's model `model_opaque_lights_fsync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_opaque_lights_fsync_at_model : Prop :=
  obligation_optimal_time_opaque_lights_fsync (M := model_opaque_lights_fsync) (hassumptions := model_opaque_lights_fsync_assumptions)

theorem obligation_optimal_time_opaque_lights_fsync_at_model_iff : obligation_optimal_time_opaque_lights_fsync_at_model ↔
    obligation_optimal_time_opaque_lights_fsync (M := model_opaque_lights_fsync) (hassumptions := model_opaque_lights_fsync_assumptions) :=
  Iff.rfl

end Claims.uniform_circle_formation
