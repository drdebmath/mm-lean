module

public import MobilityMatters.Survey.PatternSequences.LightsAsyncBinding

@[expose] public section

/-!
# The rows of the variant `lights_async` of the family `pattern-sequences`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.pattern_sequences

open MobilityMatters.Formalization
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel

/-- `obligation_Das2020Luminous_lights_async_0` at the variant's model `model_lights_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Das2020Luminous_lights_async_0_at_model : Prop :=
  obligation_Das2020Luminous_lights_async_0 (M := model_lights_async) (hassumptions := model_lights_async_assumptions)

theorem obligation_Das2020Luminous_lights_async_0_at_model_iff : obligation_Das2020Luminous_lights_async_0_at_model ↔
    obligation_Das2020Luminous_lights_async_0 (M := model_lights_async) (hassumptions := model_lights_async_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Das2020Luminous_lights_async_1` at the variant's model `model_lights_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Das2020Luminous_lights_async_1_at_model : Prop :=
  obligation_lb_Das2020Luminous_lights_async_1 (M := model_lights_async) (hassumptions := model_lights_async_assumptions)

theorem obligation_lb_Das2020Luminous_lights_async_1_at_model_iff : obligation_lb_Das2020Luminous_lights_async_1_at_model ↔
    obligation_lb_Das2020Luminous_lights_async_1 (M := model_lights_async) (hassumptions := model_lights_async_assumptions) :=
  Iff.rfl

end Claims.pattern_sequences
