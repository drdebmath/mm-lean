module

public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeGlobal
public import MobilityMatters.Assemble.CollaborativeExploration

@[expose] public section

/-!
# The rows of the variant `tree_global` of the family `collaborative-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.collaborative_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.CollaborativeExploration.Models

/-- `obligation_Fraigniaud2006Collective_tree_global_0` at the variant's model `model_tree_global`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Fraigniaud2006Collective_tree_global_0_at_model : Prop :=
  obligation_Fraigniaud2006Collective_tree_global_0 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide))

theorem obligation_Fraigniaud2006Collective_tree_global_0_at_model_iff : obligation_Fraigniaud2006Collective_tree_global_0_at_model ↔
    obligation_Fraigniaud2006Collective_tree_global_0 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide)) :=
  Iff.rfl

/-- `obligation_Cosson2023BFDN_tree_global_1` at the variant's model `model_tree_global`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cosson2023BFDN_tree_global_1_at_model : Prop :=
  obligation_Cosson2023BFDN_tree_global_1 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide))

theorem obligation_Cosson2023BFDN_tree_global_1_at_model_iff : obligation_Cosson2023BFDN_tree_global_1_at_model ↔
    obligation_Cosson2023BFDN_tree_global_1 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide)) :=
  Iff.rfl

/-- `obligation_Cosson2024Mining_tree_global_2` at the variant's model `model_tree_global`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cosson2024Mining_tree_global_2_at_model : Prop :=
  obligation_Cosson2024Mining_tree_global_2 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide))

theorem obligation_Cosson2024Mining_tree_global_2_at_model_iff : obligation_Cosson2024Mining_tree_global_2_at_model ↔
    obligation_Cosson2024Mining_tree_global_2 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide)) :=
  Iff.rfl

/-- `obligation_Cosson2024Potential_tree_global_3` at the variant's model `model_tree_global`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cosson2024Potential_tree_global_3_at_model : Prop :=
  obligation_Cosson2024Potential_tree_global_3 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide))

theorem obligation_Cosson2024Potential_tree_global_3_at_model_iff : obligation_Cosson2024Potential_tree_global_3_at_model ↔
    obligation_Cosson2024Potential_tree_global_3 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide)) :=
  Iff.rfl

/-- `obligation_Cosson2026Polylog_tree_global_4` at the variant's model `model_tree_global`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cosson2026Polylog_tree_global_4_at_model : Prop :=
  obligation_Cosson2026Polylog_tree_global_4 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide))

theorem obligation_Cosson2026Polylog_tree_global_4_at_model_iff : obligation_Cosson2026Polylog_tree_global_4_at_model ↔
    obligation_Cosson2026Polylog_tree_global_4 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide)) :=
  Iff.rfl

/-- `obligation_lb_Disser2020General_tree_global_0` at the variant's model `model_tree_global`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Disser2020General_tree_global_0_at_model : Prop :=
  obligation_lb_Disser2020General_tree_global_0 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide))

theorem obligation_lb_Disser2020General_tree_global_0_at_model_iff : obligation_lb_Disser2020General_tree_global_0_at_model ↔
    obligation_lb_Disser2020General_tree_global_0 (M := model_tree_global) (hassumptions := model_tree_global_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_global (by decide)) :=
  Iff.rfl

end Claims.collaborative_exploration
