module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.LightsSsyncSelfstab

@[expose] public section

/-!
# The rows of the variant `lights_ssync_selfstab` of the family `gathering`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- `obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0` at the variant's model `model_lights_ssync_selfstab`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0_at_model : Prop :=
  obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0 (M := model_lights_ssync_selfstab) (hassumptions := model_lights_ssync_selfstab_assumptions)

theorem obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0_at_model_iff : obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0_at_model ↔
    obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0 (M := model_lights_ssync_selfstab) (hassumptions := model_lights_ssync_selfstab_assumptions) :=
  Iff.rfl

/-- `obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0` at the generated sibling `model_lights_ssync_selfstab_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0_at_model_lights_ssync_selfstab_program_lights : Prop :=
  obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0 (M := model_lights_ssync_selfstab_program_lights) (hassumptions := model_lights_ssync_selfstab_program_lights_assumptions)

theorem obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0_at_model_lights_ssync_selfstab_program_lights_iff : obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0_at_model_lights_ssync_selfstab_program_lights ↔
    obligation_Bonnet2026Deterministic_lights_ssync_selfstab_0 (M := model_lights_ssync_selfstab_program_lights) (hassumptions := model_lights_ssync_selfstab_program_lights_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0` at the variant's model `model_lights_ssync_selfstab`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0_at_model : Prop :=
  obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0 (M := model_lights_ssync_selfstab) (hassumptions := model_lights_ssync_selfstab_assumptions)

theorem obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0_at_model_iff : obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0_at_model ↔
    obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0 (M := model_lights_ssync_selfstab) (hassumptions := model_lights_ssync_selfstab_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0` at the generated sibling `model_lights_ssync_selfstab_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0_at_model_lights_ssync_selfstab_program_lights : Prop :=
  obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0 (M := model_lights_ssync_selfstab_program_lights) (hassumptions := model_lights_ssync_selfstab_program_lights_assumptions)

theorem obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0_at_model_lights_ssync_selfstab_program_lights_iff : obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0_at_model_lights_ssync_selfstab_program_lights ↔
    obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0 (M := model_lights_ssync_selfstab_program_lights) (hassumptions := model_lights_ssync_selfstab_program_lights_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_lights_ssync_selfstab` at the variant's model `model_lights_ssync_selfstab`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_lights_ssync_selfstab_at_model : Prop :=
  obligation_optimal_colours_lights_ssync_selfstab (M := model_lights_ssync_selfstab) (hassumptions := model_lights_ssync_selfstab_assumptions)

theorem obligation_optimal_colours_lights_ssync_selfstab_at_model_iff : obligation_optimal_colours_lights_ssync_selfstab_at_model ↔
    obligation_optimal_colours_lights_ssync_selfstab (M := model_lights_ssync_selfstab) (hassumptions := model_lights_ssync_selfstab_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_lights_ssync_selfstab` at the generated sibling `model_lights_ssync_selfstab_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_lights_ssync_selfstab_at_model_lights_ssync_selfstab_program_lights : Prop :=
  obligation_optimal_colours_lights_ssync_selfstab (M := model_lights_ssync_selfstab_program_lights) (hassumptions := model_lights_ssync_selfstab_program_lights_assumptions)

theorem obligation_optimal_colours_lights_ssync_selfstab_at_model_lights_ssync_selfstab_program_lights_iff : obligation_optimal_colours_lights_ssync_selfstab_at_model_lights_ssync_selfstab_program_lights ↔
    obligation_optimal_colours_lights_ssync_selfstab (M := model_lights_ssync_selfstab_program_lights) (hassumptions := model_lights_ssync_selfstab_program_lights_assumptions) :=
  Iff.rfl

end Claims.gathering
