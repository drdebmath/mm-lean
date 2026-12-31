module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.FcomSequential

@[expose] public section

/-!
# The rows of the variant `fcom_sequential` of the family `gathering`, bound to its model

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

/-- `obligation_Terai2023Gathering_fcom_sequential_0` at the variant's model `model_fcom_sequential`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Terai2023Gathering_fcom_sequential_0_at_model : Prop :=
  obligation_Terai2023Gathering_fcom_sequential_0 (M := model_fcom_sequential) (hassumptions := model_fcom_sequential_assumptions)

theorem obligation_Terai2023Gathering_fcom_sequential_0_at_model_iff : obligation_Terai2023Gathering_fcom_sequential_0_at_model ↔
    obligation_Terai2023Gathering_fcom_sequential_0 (M := model_fcom_sequential) (hassumptions := model_fcom_sequential_assumptions) :=
  Iff.rfl

/-- `obligation_Terai2023Gathering_fcom_sequential_0` at the generated sibling `model_fcom_sequential_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Terai2023Gathering_fcom_sequential_0_at_model_fcom_sequential_program_lights : Prop :=
  obligation_Terai2023Gathering_fcom_sequential_0 (M := model_fcom_sequential_program_lights) (hassumptions := model_fcom_sequential_program_lights_assumptions)

theorem obligation_Terai2023Gathering_fcom_sequential_0_at_model_fcom_sequential_program_lights_iff : obligation_Terai2023Gathering_fcom_sequential_0_at_model_fcom_sequential_program_lights ↔
    obligation_Terai2023Gathering_fcom_sequential_0 (M := model_fcom_sequential_program_lights) (hassumptions := model_fcom_sequential_program_lights_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Terai2023Gathering_fcom_sequential_0` at the variant's model `model_fcom_sequential`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Terai2023Gathering_fcom_sequential_0_at_model : Prop :=
  obligation_lb_Terai2023Gathering_fcom_sequential_0 (M := model_fcom_sequential) (hassumptions := model_fcom_sequential_assumptions)

theorem obligation_lb_Terai2023Gathering_fcom_sequential_0_at_model_iff : obligation_lb_Terai2023Gathering_fcom_sequential_0_at_model ↔
    obligation_lb_Terai2023Gathering_fcom_sequential_0 (M := model_fcom_sequential) (hassumptions := model_fcom_sequential_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Terai2023Gathering_fcom_sequential_0` at the generated sibling `model_fcom_sequential_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Terai2023Gathering_fcom_sequential_0_at_model_fcom_sequential_program_lights : Prop :=
  obligation_lb_Terai2023Gathering_fcom_sequential_0 (M := model_fcom_sequential_program_lights) (hassumptions := model_fcom_sequential_program_lights_assumptions)

theorem obligation_lb_Terai2023Gathering_fcom_sequential_0_at_model_fcom_sequential_program_lights_iff : obligation_lb_Terai2023Gathering_fcom_sequential_0_at_model_fcom_sequential_program_lights ↔
    obligation_lb_Terai2023Gathering_fcom_sequential_0 (M := model_fcom_sequential_program_lights) (hassumptions := model_fcom_sequential_program_lights_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_fcom_sequential` at the variant's model `model_fcom_sequential`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_fcom_sequential_at_model : Prop :=
  obligation_optimal_colours_fcom_sequential (M := model_fcom_sequential) (hassumptions := model_fcom_sequential_assumptions)

theorem obligation_optimal_colours_fcom_sequential_at_model_iff : obligation_optimal_colours_fcom_sequential_at_model ↔
    obligation_optimal_colours_fcom_sequential (M := model_fcom_sequential) (hassumptions := model_fcom_sequential_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_fcom_sequential` at the generated sibling `model_fcom_sequential_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_fcom_sequential_at_model_fcom_sequential_program_lights : Prop :=
  obligation_optimal_colours_fcom_sequential (M := model_fcom_sequential_program_lights) (hassumptions := model_fcom_sequential_program_lights_assumptions)

theorem obligation_optimal_colours_fcom_sequential_at_model_fcom_sequential_program_lights_iff : obligation_optimal_colours_fcom_sequential_at_model_fcom_sequential_program_lights ↔
    obligation_optimal_colours_fcom_sequential (M := model_fcom_sequential_program_lights) (hassumptions := model_fcom_sequential_program_lights_assumptions) :=
  Iff.rfl

end Claims.gathering
