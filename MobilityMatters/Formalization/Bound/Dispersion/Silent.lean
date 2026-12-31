module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Silent

@[expose] public section

/-!
# The rows of the variant `silent` of the family `dispersion`, bound to its model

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

/-- `obligation_Gorain2022Silent_silent_0` at the variant's model `model_silent`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Gorain2022Silent_silent_0_at_model : Prop :=
  obligation_Gorain2022Silent_silent_0 (M := model_silent) (hassumptions := model_silent_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start)

theorem obligation_Gorain2022Silent_silent_0_at_model_iff : obligation_Gorain2022Silent_silent_0_at_model ↔
    obligation_Gorain2022Silent_silent_0 (M := model_silent) (hassumptions := model_silent_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start) :=
  Iff.rfl

/-- The class of instances of `obligation_Gorain2022Silent_silent_0_at_model` has a member that `model_silent` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Gorain2022Silent_silent_0_at_model_inhabited : Prop :=
  ∃ alg : model_silent.Algo, ∃ w : model_silent.World, model_silent.admits alg w ∧ (fun w => MobilityMatters.Graphs.Rooted w.start) w

end Claims.dispersion
