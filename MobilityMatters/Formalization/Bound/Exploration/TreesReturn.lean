module

public import MobilityMatters.Survey.Exploration.Models.Assumptions.TreesReturn

@[expose] public section

/-!
# The rows of the variant `trees_return` of the family `exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.Exploration.Models

/-- `obligation_Diks2004Tree_trees_return_0` at the variant's model `model_trees_return`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Diks2004Tree_trees_return_0_at_model : Prop :=
  obligation_Diks2004Tree_trees_return_0 (M := model_trees_return) (hassumptions := model_trees_return_assumptions)

theorem obligation_Diks2004Tree_trees_return_0_at_model_iff : obligation_Diks2004Tree_trees_return_0_at_model ↔
    obligation_Diks2004Tree_trees_return_0 (M := model_trees_return) (hassumptions := model_trees_return_assumptions) :=
  Iff.rfl

/-- `obligation_Ambuhl2011Tree_trees_return_1` at the variant's model `model_trees_return`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Ambuhl2011Tree_trees_return_1_at_model : Prop :=
  obligation_Ambuhl2011Tree_trees_return_1 (M := model_trees_return) (hassumptions := model_trees_return_assumptions)

theorem obligation_Ambuhl2011Tree_trees_return_1_at_model_iff : obligation_Ambuhl2011Tree_trees_return_1_at_model ↔
    obligation_Ambuhl2011Tree_trees_return_1 (M := model_trees_return) (hassumptions := model_trees_return_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Diks2004Tree_trees_return_0` at the variant's model `model_trees_return`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Diks2004Tree_trees_return_0_at_model : Prop :=
  obligation_lb_Diks2004Tree_trees_return_0 (M := model_trees_return) (hassumptions := model_trees_return_assumptions)

theorem obligation_lb_Diks2004Tree_trees_return_0_at_model_iff : obligation_lb_Diks2004Tree_trees_return_0_at_model ↔
    obligation_lb_Diks2004Tree_trees_return_0 (M := model_trees_return) (hassumptions := model_trees_return_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_memory_trees_return` at the variant's model `model_trees_return`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_memory_trees_return_at_model : Prop :=
  obligation_optimal_memory_trees_return (M := model_trees_return) (hassumptions := model_trees_return_assumptions)

theorem obligation_optimal_memory_trees_return_at_model_iff : obligation_optimal_memory_trees_return_at_model ↔
    obligation_optimal_memory_trees_return (M := model_trees_return) (hassumptions := model_trees_return_assumptions) :=
  Iff.rfl

end Claims.exploration
