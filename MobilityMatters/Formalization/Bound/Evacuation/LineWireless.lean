module

public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineWireless

@[expose] public section

/-!
# The rows of the variant `line_wireless` of the family `evacuation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.evacuation

open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation.Models

/-- `obligation_BaezaYates1995Parallel_line_wireless_0` at the variant's model `model_line_wireless`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_BaezaYates1995Parallel_line_wireless_0_at_model : Prop :=
  obligation_BaezaYates1995Parallel_line_wireless_0 (M := model_line_wireless) (hassumptions := model_line_wireless_assumptions)

theorem obligation_BaezaYates1995Parallel_line_wireless_0_at_model_iff : obligation_BaezaYates1995Parallel_line_wireless_0_at_model ↔
    obligation_BaezaYates1995Parallel_line_wireless_0 (M := model_line_wireless) (hassumptions := model_line_wireless_assumptions) :=
  Iff.rfl

/-- `obligation_Bampas2019Speeds_line_wireless_1` at the variant's model `model_line_wireless`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bampas2019Speeds_line_wireless_1_at_model : Prop :=
  obligation_Bampas2019Speeds_line_wireless_1 (M := model_line_wireless) (hassumptions := model_line_wireless_assumptions)

theorem obligation_Bampas2019Speeds_line_wireless_1_at_model_iff : obligation_Bampas2019Speeds_line_wireless_1_at_model ↔
    obligation_Bampas2019Speeds_line_wireless_1 (M := model_line_wireless) (hassumptions := model_line_wireless_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0` at the variant's model `model_line_wireless`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0_at_model : Prop :=
  obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0 (M := model_line_wireless) (hassumptions := model_line_wireless_assumptions)

theorem obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0_at_model_iff : obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0_at_model ↔
    obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0 (M := model_line_wireless) (hassumptions := model_line_wireless_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Bampas2019Speeds_line_wireless_1` at the variant's model `model_line_wireless`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bampas2019Speeds_line_wireless_1_at_model : Prop :=
  obligation_lb_Bampas2019Speeds_line_wireless_1 (M := model_line_wireless) (hassumptions := model_line_wireless_assumptions)

theorem obligation_lb_Bampas2019Speeds_line_wireless_1_at_model_iff : obligation_lb_Bampas2019Speeds_line_wireless_1_at_model ↔
    obligation_lb_Bampas2019Speeds_line_wireless_1 (M := model_line_wireless) (hassumptions := model_line_wireless_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_line_wireless` at the variant's model `model_line_wireless`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_line_wireless_at_model : Prop :=
  obligation_optimal_time_line_wireless (M := model_line_wireless) (hassumptions := model_line_wireless_assumptions)

theorem obligation_optimal_time_line_wireless_at_model_iff : obligation_optimal_time_line_wireless_at_model ↔
    obligation_optimal_time_line_wireless (M := model_line_wireless) (hassumptions := model_line_wireless_assumptions) :=
  Iff.rfl

end Claims.evacuation
