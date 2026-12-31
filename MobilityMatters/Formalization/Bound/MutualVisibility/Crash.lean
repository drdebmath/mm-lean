module

public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.Crash

@[expose] public section

/-!
# The rows of the variant `crash` of the family `mutual-visibility`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.mutual_visibility

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- `obligation_Aljohani2018Faults_crash_0` at the variant's model `model_crash`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Aljohani2018Faults_crash_0_at_model : Prop :=
  obligation_Aljohani2018Faults_crash_0 (M := model_crash) (hassumptions := model_crash_assumptions)

theorem obligation_Aljohani2018Faults_crash_0_at_model_iff : obligation_Aljohani2018Faults_crash_0_at_model ↔
    obligation_Aljohani2018Faults_crash_0 (M := model_crash) (hassumptions := model_crash_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_crash` at the variant's model `model_crash`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_crash_at_model : Prop :=
  obligation_optimal_colours_crash (M := model_crash) (hassumptions := model_crash_assumptions)

theorem obligation_optimal_colours_crash_at_model_iff : obligation_optimal_colours_crash_at_model ↔
    obligation_optimal_colours_crash (M := model_crash) (hassumptions := model_crash_assumptions) :=
  Iff.rfl

end Claims.mutual_visibility
