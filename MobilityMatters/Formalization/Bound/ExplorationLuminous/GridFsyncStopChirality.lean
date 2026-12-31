module

public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridFsyncStopChirality

@[expose] public section

/-!
# The rows of the variant `grid_fsync_stop_chirality` of the family `exploration-luminous`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.exploration_luminous

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- `obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0` at the variant's model `model_grid_fsync_stop_chirality`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0_at_model : Prop :=
  obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0 (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions)

theorem obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0_at_model_iff : obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0_at_model ↔
    obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0 (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions) :=
  Iff.rfl

/-- `obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1` at the variant's model `model_grid_fsync_stop_chirality`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1_at_model : Prop :=
  obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1 (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions)

theorem obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1_at_model_iff : obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1_at_model ↔
    obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1 (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0` at the variant's model `model_grid_fsync_stop_chirality`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0_at_model : Prop :=
  obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0 (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions)

theorem obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0_at_model_iff : obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0_at_model ↔
    obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0 (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1` at the variant's model `model_grid_fsync_stop_chirality`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1_at_model : Prop :=
  obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1 (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions)

theorem obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1_at_model_iff : obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1_at_model ↔
    obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1 (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_agents_grid_fsync_stop_chirality` at the variant's model `model_grid_fsync_stop_chirality`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_grid_fsync_stop_chirality_at_model : Prop :=
  obligation_optimal_agents_grid_fsync_stop_chirality (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions)

theorem obligation_optimal_agents_grid_fsync_stop_chirality_at_model_iff : obligation_optimal_agents_grid_fsync_stop_chirality_at_model ↔
    obligation_optimal_agents_grid_fsync_stop_chirality (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_grid_fsync_stop_chirality` at the variant's model `model_grid_fsync_stop_chirality`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_grid_fsync_stop_chirality_at_model : Prop :=
  obligation_optimal_colours_grid_fsync_stop_chirality (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions)

theorem obligation_optimal_colours_grid_fsync_stop_chirality_at_model_iff : obligation_optimal_colours_grid_fsync_stop_chirality_at_model ↔
    obligation_optimal_colours_grid_fsync_stop_chirality (M := model_grid_fsync_stop_chirality) (hassumptions := model_grid_fsync_stop_chirality_assumptions) :=
  Iff.rfl

end Claims.exploration_luminous
