module

public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TriangularFsyncPerpetual

@[expose] public section

/-!
# The rows of the variant `triangular_fsync_perpetual` of the family `exploration-luminous`, bound to its model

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

/-- `obligation_Das2025Triangular_triangular_fsync_perpetual_0` at the variant's model `model_triangular_fsync_perpetual`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Das2025Triangular_triangular_fsync_perpetual_0_at_model : Prop :=
  obligation_Das2025Triangular_triangular_fsync_perpetual_0 (M := model_triangular_fsync_perpetual) (hassumptions := model_triangular_fsync_perpetual_assumptions)

theorem obligation_Das2025Triangular_triangular_fsync_perpetual_0_at_model_iff : obligation_Das2025Triangular_triangular_fsync_perpetual_0_at_model ↔
    obligation_Das2025Triangular_triangular_fsync_perpetual_0 (M := model_triangular_fsync_perpetual) (hassumptions := model_triangular_fsync_perpetual_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Das2025Triangular_triangular_fsync_perpetual_0` at the variant's model `model_triangular_fsync_perpetual`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Das2025Triangular_triangular_fsync_perpetual_0_at_model : Prop :=
  obligation_lb_Das2025Triangular_triangular_fsync_perpetual_0 (M := model_triangular_fsync_perpetual) (hassumptions := model_triangular_fsync_perpetual_assumptions)

theorem obligation_lb_Das2025Triangular_triangular_fsync_perpetual_0_at_model_iff : obligation_lb_Das2025Triangular_triangular_fsync_perpetual_0_at_model ↔
    obligation_lb_Das2025Triangular_triangular_fsync_perpetual_0 (M := model_triangular_fsync_perpetual) (hassumptions := model_triangular_fsync_perpetual_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Das2025Triangular_triangular_fsync_perpetual_1` at the variant's model `model_triangular_fsync_perpetual`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Das2025Triangular_triangular_fsync_perpetual_1_at_model : Prop :=
  obligation_lb_Das2025Triangular_triangular_fsync_perpetual_1 (M := model_triangular_fsync_perpetual) (hassumptions := model_triangular_fsync_perpetual_assumptions)

theorem obligation_lb_Das2025Triangular_triangular_fsync_perpetual_1_at_model_iff : obligation_lb_Das2025Triangular_triangular_fsync_perpetual_1_at_model ↔
    obligation_lb_Das2025Triangular_triangular_fsync_perpetual_1 (M := model_triangular_fsync_perpetual) (hassumptions := model_triangular_fsync_perpetual_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_agents_triangular_fsync_perpetual` at the variant's model `model_triangular_fsync_perpetual`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_triangular_fsync_perpetual_at_model : Prop :=
  obligation_optimal_agents_triangular_fsync_perpetual (M := model_triangular_fsync_perpetual) (hassumptions := model_triangular_fsync_perpetual_assumptions)

theorem obligation_optimal_agents_triangular_fsync_perpetual_at_model_iff : obligation_optimal_agents_triangular_fsync_perpetual_at_model ↔
    obligation_optimal_agents_triangular_fsync_perpetual (M := model_triangular_fsync_perpetual) (hassumptions := model_triangular_fsync_perpetual_assumptions) :=
  Iff.rfl

/-- `open_triangular_fsync_perpetual_exploration_luminous_0` at the variant's model `model_triangular_fsync_perpetual`: a proof counts for the row only with this statement (`accept.py`). -/
def open_triangular_fsync_perpetual_exploration_luminous_0_at_model : Prop :=
  open_triangular_fsync_perpetual_exploration_luminous_0 (M := model_triangular_fsync_perpetual) (hassumptions := model_triangular_fsync_perpetual_assumptions)

theorem open_triangular_fsync_perpetual_exploration_luminous_0_at_model_iff : open_triangular_fsync_perpetual_exploration_luminous_0_at_model ↔
    open_triangular_fsync_perpetual_exploration_luminous_0 (M := model_triangular_fsync_perpetual) (hassumptions := model_triangular_fsync_perpetual_assumptions) :=
  Iff.rfl

end Claims.exploration_luminous
