module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.LimitedCompassRigid

@[expose] public section

/-!
# The rows of the variant `limited_compass_rigid` of the family `gathering`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- `obligation_Poudel2021TimeOptimal_limited_compass_rigid_0` at the variant's model `model_limited_compass_rigid`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Poudel2021TimeOptimal_limited_compass_rigid_0_at_model : Prop :=
  obligation_Poudel2021TimeOptimal_limited_compass_rigid_0 (M := model_limited_compass_rigid) (hassumptions := model_limited_compass_rigid_assumptions)

theorem obligation_Poudel2021TimeOptimal_limited_compass_rigid_0_at_model_iff : obligation_Poudel2021TimeOptimal_limited_compass_rigid_0_at_model ↔
    obligation_Poudel2021TimeOptimal_limited_compass_rigid_0 (M := model_limited_compass_rigid) (hassumptions := model_limited_compass_rigid_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_limited_compass_rigid` at the variant's model `model_limited_compass_rigid`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_limited_compass_rigid_at_model : Prop :=
  obligation_optimal_colours_limited_compass_rigid (M := model_limited_compass_rigid) (hassumptions := model_limited_compass_rigid_assumptions)

theorem obligation_optimal_colours_limited_compass_rigid_at_model_iff : obligation_optimal_colours_limited_compass_rigid_at_model ↔
    obligation_optimal_colours_limited_compass_rigid (M := model_limited_compass_rigid) (hassumptions := model_limited_compass_rigid_assumptions) :=
  Iff.rfl

end Claims.gathering
