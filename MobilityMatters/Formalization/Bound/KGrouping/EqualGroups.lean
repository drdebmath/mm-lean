module

public import MobilityMatters.Survey.KGrouping.EqualGroupsModel

@[expose] public section

/-!
# The rows of the variant `equal_groups` of the family `k-grouping`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.k_grouping

open MobilityMatters.Formalization
open MobilityMatters.Survey.KGrouping.EqualGroupsModel

/-- `obligation_Efrima2009Partition_equal_groups_0` at the variant's model `model_equal_groups`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Efrima2009Partition_equal_groups_0_at_model : Prop :=
  obligation_Efrima2009Partition_equal_groups_0 (M := model_equal_groups) (hassumptions := model_equal_groups_assumptions)

theorem obligation_Efrima2009Partition_equal_groups_0_at_model_iff : obligation_Efrima2009Partition_equal_groups_0_at_model ↔
    obligation_Efrima2009Partition_equal_groups_0 (M := model_equal_groups) (hassumptions := model_equal_groups_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_equal_groups` at the variant's model `model_equal_groups`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_equal_groups_at_model : Prop :=
  obligation_optimal_colours_equal_groups (M := model_equal_groups) (hassumptions := model_equal_groups_assumptions)

theorem obligation_optimal_colours_equal_groups_at_model_iff : obligation_optimal_colours_equal_groups_at_model ↔
    obligation_optimal_colours_equal_groups (M := model_equal_groups) (hassumptions := model_equal_groups_assumptions) :=
  Iff.rfl

end Claims.k_grouping
