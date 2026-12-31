module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFcomSsync
public import MobilityMatters.Survey.Gathering.TwoRobotNormalised

@[expose] public section

/-!
# The rows of the variant `two_fcom_ssync` of the family `gathering`, bound to its model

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

/-- `obligation_Flocchini2016Constant_two_fcom_ssync_0` at the variant's model `model_two_fcom_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Flocchini2016Constant_two_fcom_ssync_0_at_model : Prop :=
  obligation_Flocchini2016Constant_two_fcom_ssync_0 (M := model_two_fcom_ssync) (hassumptions := model_two_fcom_ssync_assumptions)

theorem obligation_Flocchini2016Constant_two_fcom_ssync_0_at_model_iff : obligation_Flocchini2016Constant_two_fcom_ssync_0_at_model ↔
    obligation_Flocchini2016Constant_two_fcom_ssync_0 (M := model_two_fcom_ssync) (hassumptions := model_two_fcom_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_Flocchini2016Constant_two_fcom_ssync_0` at the generated sibling `model_two_fcom_ssync_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Flocchini2016Constant_two_fcom_ssync_0_at_model_two_fcom_ssync_program_lights : Prop :=
  obligation_Flocchini2016Constant_two_fcom_ssync_0 (M := model_two_fcom_ssync_program_lights) (hassumptions := model_two_fcom_ssync_program_lights_assumptions)

theorem obligation_Flocchini2016Constant_two_fcom_ssync_0_at_model_two_fcom_ssync_program_lights_iff : obligation_Flocchini2016Constant_two_fcom_ssync_0_at_model_two_fcom_ssync_program_lights ↔
    obligation_Flocchini2016Constant_two_fcom_ssync_0 (M := model_two_fcom_ssync_program_lights) (hassumptions := model_two_fcom_ssync_program_lights_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Otaka2026TwoState_two_fcom_ssync_0` at the variant's model `model_two_fcom_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_at_model : Prop :=
  obligation_lb_Otaka2026TwoState_two_fcom_ssync_0 (M := model_two_fcom_ssync) (hassumptions := model_two_fcom_ssync_assumptions)

theorem obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_at_model_iff : obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_at_model ↔
    obligation_lb_Otaka2026TwoState_two_fcom_ssync_0 (M := model_two_fcom_ssync) (hassumptions := model_two_fcom_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Otaka2026TwoState_two_fcom_ssync_0` at the generated sibling `model_two_fcom_ssync_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_at_model_two_fcom_ssync_program_lights : Prop :=
  obligation_lb_Otaka2026TwoState_two_fcom_ssync_0 (M := model_two_fcom_ssync_program_lights) (hassumptions := model_two_fcom_ssync_program_lights_assumptions)

theorem obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_at_model_two_fcom_ssync_program_lights_iff : obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_at_model_two_fcom_ssync_program_lights ↔
    obligation_lb_Otaka2026TwoState_two_fcom_ssync_0 (M := model_two_fcom_ssync_program_lights) (hassumptions := model_two_fcom_ssync_program_lights_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Okumura2023External_two_fcom_ssync_1` at the variant's model `model_two_fcom_ssync`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Okumura2023External_two_fcom_ssync_1_at_model : Prop :=
  obligation_lb_Okumura2023External_two_fcom_ssync_1 (M := model_two_fcom_ssync) (hassumptions := model_two_fcom_ssync_assumptions)
    (programs := MobilityMatters.Survey.Gathering.TwoRobotNormalised.ClassL)

theorem obligation_lb_Okumura2023External_two_fcom_ssync_1_at_model_iff : obligation_lb_Okumura2023External_two_fcom_ssync_1_at_model ↔
    obligation_lb_Okumura2023External_two_fcom_ssync_1 (M := model_two_fcom_ssync) (hassumptions := model_two_fcom_ssync_assumptions)
    (programs := MobilityMatters.Survey.Gathering.TwoRobotNormalised.ClassL) :=
  Iff.rfl

/-- The class of programs of `obligation_lb_Okumura2023External_two_fcom_ssync_1_at_model` has a solver in `model_two_fcom_ssync` (`Model.ProgramsMet`). -/
def obligation_lb_Okumura2023External_two_fcom_ssync_1_at_model_programs_met : Prop :=
  Model.ProgramsMet model_two_fcom_ssync (MobilityMatters.Survey.Gathering.TwoRobotNormalised.ClassL)

/-- `obligation_lb_Okumura2023External_two_fcom_ssync_1` at the generated sibling `model_two_fcom_ssync_program_lights`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Okumura2023External_two_fcom_ssync_1_at_model_two_fcom_ssync_program_lights : Prop :=
  obligation_lb_Okumura2023External_two_fcom_ssync_1 (M := model_two_fcom_ssync_program_lights) (hassumptions := model_two_fcom_ssync_program_lights_assumptions)
    (programs := MobilityMatters.Survey.Gathering.TwoRobotNormalised.ClassL)

theorem obligation_lb_Okumura2023External_two_fcom_ssync_1_at_model_two_fcom_ssync_program_lights_iff : obligation_lb_Okumura2023External_two_fcom_ssync_1_at_model_two_fcom_ssync_program_lights ↔
    obligation_lb_Okumura2023External_two_fcom_ssync_1 (M := model_two_fcom_ssync_program_lights) (hassumptions := model_two_fcom_ssync_program_lights_assumptions)
    (programs := MobilityMatters.Survey.Gathering.TwoRobotNormalised.ClassL) :=
  Iff.rfl

/-- `obligation_optimal_colours_two_fcom_ssync` at the variant's model `model_two_fcom_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_two_fcom_ssync_at_model : Prop :=
  obligation_optimal_colours_two_fcom_ssync (M := model_two_fcom_ssync) (hassumptions := model_two_fcom_ssync_assumptions)

theorem obligation_optimal_colours_two_fcom_ssync_at_model_iff : obligation_optimal_colours_two_fcom_ssync_at_model ↔
    obligation_optimal_colours_two_fcom_ssync (M := model_two_fcom_ssync) (hassumptions := model_two_fcom_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_two_fcom_ssync` at the generated sibling `model_two_fcom_ssync_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_two_fcom_ssync_at_model_two_fcom_ssync_program_lights : Prop :=
  obligation_optimal_colours_two_fcom_ssync (M := model_two_fcom_ssync_program_lights) (hassumptions := model_two_fcom_ssync_program_lights_assumptions)

theorem obligation_optimal_colours_two_fcom_ssync_at_model_two_fcom_ssync_program_lights_iff : obligation_optimal_colours_two_fcom_ssync_at_model_two_fcom_ssync_program_lights ↔
    obligation_optimal_colours_two_fcom_ssync (M := model_two_fcom_ssync_program_lights) (hassumptions := model_two_fcom_ssync_program_lights_assumptions) :=
  Iff.rfl

end Claims.gathering
