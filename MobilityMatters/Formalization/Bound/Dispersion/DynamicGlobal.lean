module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DynamicGlobal

@[expose] public section

/-!
# The rows of the variant `dynamic_global` of the family `dispersion`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.dispersion

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models

/-- `obligation_Kshemkalyani2020Dynamic_dynamic_global_0` at the variant's model `model_dynamic_global`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kshemkalyani2020Dynamic_dynamic_global_0_at_model : Prop :=
  obligation_Kshemkalyani2020Dynamic_dynamic_global_0 (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions)

theorem obligation_Kshemkalyani2020Dynamic_dynamic_global_0_at_model_iff : obligation_Kshemkalyani2020Dynamic_dynamic_global_0_at_model ↔
    obligation_Kshemkalyani2020Dynamic_dynamic_global_0 (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions) :=
  Iff.rfl

/-- `obligation_Saxena2025PathConnected_dynamic_global_1` at the variant's model `model_dynamic_global`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Saxena2025PathConnected_dynamic_global_1_at_model : Prop :=
  obligation_Saxena2025PathConnected_dynamic_global_1 (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions)

theorem obligation_Saxena2025PathConnected_dynamic_global_1_at_model_iff : obligation_Saxena2025PathConnected_dynamic_global_1_at_model ↔
    obligation_Saxena2025PathConnected_dynamic_global_1 (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions) :=
  Iff.rfl

/-- `obligation_Saxena2025Balanced_dynamic_global_2` at the variant's model `model_dynamic_global`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Saxena2025Balanced_dynamic_global_2_at_model : Prop :=
  obligation_Saxena2025Balanced_dynamic_global_2 (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions)

theorem obligation_Saxena2025Balanced_dynamic_global_2_at_model_iff : obligation_Saxena2025Balanced_dynamic_global_2_at_model ↔
    obligation_Saxena2025Balanced_dynamic_global_2 (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0` at the variant's model `model_dynamic_global`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0_at_model : Prop :=
  obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0 (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions)

theorem obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0_at_model_iff : obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0_at_model ↔
    obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0 (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1` at the variant's model `model_dynamic_global`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1_at_model : Prop :=
  obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1 (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions)

theorem obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1_at_model_iff : obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1_at_model ↔
    obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1 (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_memory_dynamic_global` at the variant's model `model_dynamic_global`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_memory_dynamic_global_at_model : Prop :=
  obligation_optimal_memory_dynamic_global (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions)

theorem obligation_optimal_memory_dynamic_global_at_model_iff : obligation_optimal_memory_dynamic_global_at_model ↔
    obligation_optimal_memory_dynamic_global (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_dynamic_global` at the variant's model `model_dynamic_global`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_dynamic_global_at_model : Prop :=
  obligation_optimal_time_dynamic_global (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions)

theorem obligation_optimal_time_dynamic_global_at_model_iff : obligation_optimal_time_dynamic_global_at_model ↔
    obligation_optimal_time_dynamic_global (M := model_dynamic_global) (hassumptions := model_dynamic_global_assumptions) :=
  Iff.rfl

end Claims.dispersion
