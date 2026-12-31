module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.GridOriented

@[expose] public section

/-!
# The rows of the variant `grid_oriented` of the family `dispersion`, bound to its model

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

/-- `obligation_lb_Kshemkalyani2020Grids_grid_oriented_0` at the variant's model `model_grid_oriented`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Kshemkalyani2020Grids_grid_oriented_0_at_model : Prop :=
  obligation_lb_Kshemkalyani2020Grids_grid_oriented_0 (M := model_grid_oriented) (hassumptions := model_grid_oriented_assumptions)

theorem obligation_lb_Kshemkalyani2020Grids_grid_oriented_0_at_model_iff : obligation_lb_Kshemkalyani2020Grids_grid_oriented_0_at_model ↔
    obligation_lb_Kshemkalyani2020Grids_grid_oriented_0 (M := model_grid_oriented) (hassumptions := model_grid_oriented_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Kshemkalyani2020Grids_grid_oriented_1` at the variant's model `model_grid_oriented`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Kshemkalyani2020Grids_grid_oriented_1_at_model : Prop :=
  obligation_lb_Kshemkalyani2020Grids_grid_oriented_1 (M := model_grid_oriented) (hassumptions := model_grid_oriented_assumptions)

theorem obligation_lb_Kshemkalyani2020Grids_grid_oriented_1_at_model_iff : obligation_lb_Kshemkalyani2020Grids_grid_oriented_1_at_model ↔
    obligation_lb_Kshemkalyani2020Grids_grid_oriented_1 (M := model_grid_oriented) (hassumptions := model_grid_oriented_assumptions) :=
  Iff.rfl

end Claims.dispersion
