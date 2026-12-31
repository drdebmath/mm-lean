module

public import MobilityMatters.Survey.OnlineExploration.Models.Common

@[expose] public section

/-!
# The rows of the variant `general` of the family `online-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.online_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.OnlineExploration.Common

/-- `obligation_Baligacs2026Constant_general_0` at the variant's model `model_general`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Baligacs2026Constant_general_0_at_model : Prop :=
  obligation_Baligacs2026Constant_general_0 (M := model_general) (hassumptions := model_general_assumptions)

theorem obligation_Baligacs2026Constant_general_0_at_model_iff : obligation_Baligacs2026Constant_general_0_at_model ↔
    obligation_Baligacs2026Constant_general_0 (M := model_general) (hassumptions := model_general_assumptions) :=
  Iff.rfl

/-- `obligation_Baligacs2026Sublogarithmic_general_1` at the variant's model `model_general`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Baligacs2026Sublogarithmic_general_1_at_model : Prop :=
  obligation_Baligacs2026Sublogarithmic_general_1 (M := model_general) (hassumptions := model_general_assumptions)

theorem obligation_Baligacs2026Sublogarithmic_general_1_at_model_iff : obligation_Baligacs2026Sublogarithmic_general_1_at_model ↔
    obligation_Baligacs2026Sublogarithmic_general_1 (M := model_general) (hassumptions := model_general_assumptions) :=
  Iff.rfl

/-- `obligation_Klimm2026Sublogarithmic_general_2` at the variant's model `model_general`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Klimm2026Sublogarithmic_general_2_at_model : Prop :=
  obligation_Klimm2026Sublogarithmic_general_2 (M := model_general) (hassumptions := model_general_assumptions)

theorem obligation_Klimm2026Sublogarithmic_general_2_at_model_iff : obligation_Klimm2026Sublogarithmic_general_2_at_model ↔
    obligation_Klimm2026Sublogarithmic_general_2 (M := model_general) (hassumptions := model_general_assumptions) :=
  Iff.rfl

/-- `obligation_Baligacs2026Exploration_general_3` at the variant's model `model_general`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Baligacs2026Exploration_general_3_at_model : Prop :=
  obligation_Baligacs2026Exploration_general_3 (M := model_general) (hassumptions := model_general_assumptions)

theorem obligation_Baligacs2026Exploration_general_3_at_model_iff : obligation_Baligacs2026Exploration_general_3_at_model ↔
    obligation_Baligacs2026Exploration_general_3 (M := model_general) (hassumptions := model_general_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_general_upper` at the variant's model `model_general`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_general_upper_at_model : Prop :=
  obligation_optimal_time_general_upper (M := model_general) (hassumptions := model_general_assumptions)

theorem obligation_optimal_time_general_upper_at_model_iff : obligation_optimal_time_general_upper_at_model ↔
    obligation_optimal_time_general_upper (M := model_general) (hassumptions := model_general_assumptions) :=
  Iff.rfl

end Claims.online_exploration
