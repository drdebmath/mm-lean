module

public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OpaqueLightsCompass

@[expose] public section

/-!
# The rows of the variant `opaque_lights_compass` of the family `pattern-formation`, bound to its model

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

/-- `obligation_Bose2021Opaque_opaque_lights_compass_0` at the variant's model `model_opaque_lights_compass`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bose2021Opaque_opaque_lights_compass_0_at_model : Prop :=
  obligation_Bose2021Opaque_opaque_lights_compass_0 (M := model_opaque_lights_compass) (hassumptions := model_opaque_lights_compass_assumptions)

theorem obligation_Bose2021Opaque_opaque_lights_compass_0_at_model_iff : obligation_Bose2021Opaque_opaque_lights_compass_0_at_model ↔
    obligation_Bose2021Opaque_opaque_lights_compass_0 (M := model_opaque_lights_compass) (hassumptions := model_opaque_lights_compass_assumptions) :=
  Iff.rfl

end Claims.pattern_formation
