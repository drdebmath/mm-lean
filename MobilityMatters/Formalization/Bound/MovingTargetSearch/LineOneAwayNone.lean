module

public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneAwayNone

@[expose] public section

/-!
# The rows of the variant `line_one_away_none` of the family `moving-target-search`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.moving_target_search

open MobilityMatters.Formalization
open MobilityMatters.Survey.MovingTargetSearch.Models

/-- `obligation_Coleman2022Line_line_one_away_none_0` at the variant's model `model_line_one_away_none`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Coleman2022Line_line_one_away_none_0_at_model : Prop :=
  obligation_Coleman2022Line_line_one_away_none_0 (M := model_line_one_away_none) (hassumptions := model_line_one_away_none_assumptions)

theorem obligation_Coleman2022Line_line_one_away_none_0_at_model_iff : obligation_Coleman2022Line_line_one_away_none_0_at_model ↔
    obligation_Coleman2022Line_line_one_away_none_0 (M := model_line_one_away_none) (hassumptions := model_line_one_away_none_assumptions) :=
  Iff.rfl

/-- `obligation_Coleman2024Linear_line_one_away_none_1` at the variant's model `model_line_one_away_none`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Coleman2024Linear_line_one_away_none_1_at_model : Prop :=
  obligation_Coleman2024Linear_line_one_away_none_1 (M := model_line_one_away_none) (hassumptions := model_line_one_away_none_assumptions)

theorem obligation_Coleman2024Linear_line_one_away_none_1_at_model_iff : obligation_Coleman2024Linear_line_one_away_none_1_at_model ↔
    obligation_Coleman2024Linear_line_one_away_none_1 (M := model_line_one_away_none) (hassumptions := model_line_one_away_none_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Coleman2024Linear_line_one_away_none_0` at the variant's model `model_line_one_away_none`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Coleman2024Linear_line_one_away_none_0_at_model : Prop :=
  obligation_lb_Coleman2024Linear_line_one_away_none_0 (M := model_line_one_away_none) (hassumptions := model_line_one_away_none_assumptions)

theorem obligation_lb_Coleman2024Linear_line_one_away_none_0_at_model_iff : obligation_lb_Coleman2024Linear_line_one_away_none_0_at_model ↔
    obligation_lb_Coleman2024Linear_line_one_away_none_0 (M := model_line_one_away_none) (hassumptions := model_line_one_away_none_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Alpern2003Theory_line_one_away_none_1` at the variant's model `model_line_one_away_none`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Alpern2003Theory_line_one_away_none_1_at_model : Prop :=
  obligation_lb_Alpern2003Theory_line_one_away_none_1 (M := model_line_one_away_none) (hassumptions := model_line_one_away_none_assumptions)

theorem obligation_lb_Alpern2003Theory_line_one_away_none_1_at_model_iff : obligation_lb_Alpern2003Theory_line_one_away_none_1_at_model ↔
    obligation_lb_Alpern2003Theory_line_one_away_none_1 (M := model_line_one_away_none) (hassumptions := model_line_one_away_none_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Coleman2022Line_line_one_away_none_2` at the variant's model `model_line_one_away_none`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Coleman2022Line_line_one_away_none_2_at_model : Prop :=
  obligation_lb_Coleman2022Line_line_one_away_none_2 (M := model_line_one_away_none) (hassumptions := model_line_one_away_none_assumptions)

theorem obligation_lb_Coleman2022Line_line_one_away_none_2_at_model_iff : obligation_lb_Coleman2022Line_line_one_away_none_2_at_model ↔
    obligation_lb_Coleman2022Line_line_one_away_none_2 (M := model_line_one_away_none) (hassumptions := model_line_one_away_none_assumptions) :=
  Iff.rfl

end Claims.moving_target_search
