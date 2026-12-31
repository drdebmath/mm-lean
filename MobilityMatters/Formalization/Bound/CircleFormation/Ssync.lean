module

public import MobilityMatters.Survey.CircleFormation.SsyncModel

@[expose] public section

/-!
# The rows of the variant `ssync` of the family `circle-formation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.circle_formation

open MobilityMatters.Formalization
open MobilityMatters.Survey.CircleFormation.Models

/-- `obligation_Defago2002Circle_ssync_0` at the variant's model `model_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Defago2002Circle_ssync_0_at_model : Prop :=
  obligation_Defago2002Circle_ssync_0 (M := model_ssync) (hassumptions := model_ssync_assumptions)

theorem obligation_Defago2002Circle_ssync_0_at_model_iff : obligation_Defago2002Circle_ssync_0_at_model ↔
    obligation_Defago2002Circle_ssync_0 (M := model_ssync) (hassumptions := model_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_Defago2008NonUniform_ssync_1` at the variant's model `model_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Defago2008NonUniform_ssync_1_at_model : Prop :=
  obligation_Defago2008NonUniform_ssync_1 (M := model_ssync) (hassumptions := model_ssync_assumptions)

theorem obligation_Defago2008NonUniform_ssync_1_at_model_iff : obligation_Defago2008NonUniform_ssync_1_at_model ↔
    obligation_Defago2008NonUniform_ssync_1 (M := model_ssync) (hassumptions := model_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_ssync` at the variant's model `model_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_ssync_at_model : Prop :=
  obligation_optimal_colours_ssync (M := model_ssync) (hassumptions := model_ssync_assumptions)

theorem obligation_optimal_colours_ssync_at_model_iff : obligation_optimal_colours_ssync_at_model ↔
    obligation_optimal_colours_ssync (M := model_ssync) (hassumptions := model_ssync_assumptions) :=
  Iff.rfl

end Claims.circle_formation
