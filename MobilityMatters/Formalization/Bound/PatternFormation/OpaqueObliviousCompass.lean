module

public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OpaqueObliviousCompass

@[expose] public section

/-!
# The rows of the variant `opaque_oblivious_compass` of the family `pattern-formation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.pattern_formation

open MobilityMatters.Formalization
open MobilityMatters.Survey.PatternFormation.Models

/-- `obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0` at the variant's model `model_opaque_oblivious_compass`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0_at_model : Prop :=
  obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0 (M := model_opaque_oblivious_compass) (hassumptions := model_opaque_oblivious_compass_assumptions)

theorem obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0_at_model_iff : obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0_at_model ↔
    obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0 (M := model_opaque_oblivious_compass) (hassumptions := model_opaque_oblivious_compass_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_opaque_oblivious_compass` at the variant's model `model_opaque_oblivious_compass`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_opaque_oblivious_compass_at_model : Prop :=
  obligation_optimal_colours_opaque_oblivious_compass (M := model_opaque_oblivious_compass) (hassumptions := model_opaque_oblivious_compass_assumptions)

theorem obligation_optimal_colours_opaque_oblivious_compass_at_model_iff : obligation_optimal_colours_opaque_oblivious_compass_at_model ↔
    obligation_optimal_colours_opaque_oblivious_compass (M := model_opaque_oblivious_compass) (hassumptions := model_opaque_oblivious_compass_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_opaque_oblivious_compass` at the variant's model `model_opaque_oblivious_compass`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_opaque_oblivious_compass_at_model : Prop :=
  obligation_optimal_time_opaque_oblivious_compass (M := model_opaque_oblivious_compass) (hassumptions := model_opaque_oblivious_compass_assumptions)

theorem obligation_optimal_time_opaque_oblivious_compass_at_model_iff : obligation_optimal_time_opaque_oblivious_compass_at_model ↔
    obligation_optimal_time_opaque_oblivious_compass (M := model_opaque_oblivious_compass) (hassumptions := model_opaque_oblivious_compass_assumptions) :=
  Iff.rfl

end Claims.pattern_formation
