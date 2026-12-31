module

public import MobilityMatters.Survey.LinearSearch.Models.Assumptions.LineByzantine

@[expose] public section

/-!
# The rows of the variant `line_byzantine` of the family `linear-search`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.linear_search

open MobilityMatters.Formalization
open MobilityMatters.Survey.LinearSearch.Models

/-- `obligation_Czyzowicz2021Byzantine_line_byzantine_0` at the variant's model `model_line_byzantine`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2021Byzantine_line_byzantine_0_at_model : Prop :=
  obligation_Czyzowicz2021Byzantine_line_byzantine_0 (M := model_line_byzantine) (hassumptions := model_line_byzantine_assumptions)

theorem obligation_Czyzowicz2021Byzantine_line_byzantine_0_at_model_iff : obligation_Czyzowicz2021Byzantine_line_byzantine_0_at_model ↔
    obligation_Czyzowicz2021Byzantine_line_byzantine_0 (M := model_line_byzantine) (hassumptions := model_line_byzantine_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Kupavskii2018Lower_line_byzantine_0` at the variant's model `model_line_byzantine`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Kupavskii2018Lower_line_byzantine_0_at_model : Prop :=
  obligation_lb_Kupavskii2018Lower_line_byzantine_0 (M := model_line_byzantine) (hassumptions := model_line_byzantine_assumptions)

theorem obligation_lb_Kupavskii2018Lower_line_byzantine_0_at_model_iff : obligation_lb_Kupavskii2018Lower_line_byzantine_0_at_model ↔
    obligation_lb_Kupavskii2018Lower_line_byzantine_0 (M := model_line_byzantine) (hassumptions := model_line_byzantine_assumptions) :=
  Iff.rfl

end Claims.linear_search
