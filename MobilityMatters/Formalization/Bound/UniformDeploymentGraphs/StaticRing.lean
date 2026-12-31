module

public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Assumptions.StaticRing

@[expose] public section

/-!
# The rows of the variant `static_ring` of the family `uniform-deployment-graphs`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.uniform_deployment_graphs

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformDeploymentGraphs.Models

/-- `obligation_Shibata2018Uniform_static_ring_0` at the variant's model `model_static_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Shibata2018Uniform_static_ring_0_at_model : Prop :=
  obligation_Shibata2018Uniform_static_ring_0 (M := model_static_ring) (hassumptions := model_static_ring_assumptions)

theorem obligation_Shibata2018Uniform_static_ring_0_at_model_iff : obligation_Shibata2018Uniform_static_ring_0_at_model ↔
    obligation_Shibata2018Uniform_static_ring_0 (M := model_static_ring) (hassumptions := model_static_ring_assumptions) :=
  Iff.rfl

/-- `obligation_Shibata2018Uniform_static_ring_0` at the generated sibling `model_static_ring_fifo`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Shibata2018Uniform_static_ring_0_at_model_static_ring_fifo : Prop :=
  obligation_Shibata2018Uniform_static_ring_0 (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions)

theorem obligation_Shibata2018Uniform_static_ring_0_at_model_static_ring_fifo_iff : obligation_Shibata2018Uniform_static_ring_0_at_model_static_ring_fifo ↔
    obligation_Shibata2018Uniform_static_ring_0 (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions) :=
  Iff.rfl

/-- `obligation_Shibata2018Uniform_static_ring_0_moves` at the variant's model `model_static_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Shibata2018Uniform_static_ring_0_moves_at_model : Prop :=
  obligation_Shibata2018Uniform_static_ring_0_moves (M := model_static_ring) (hassumptions := model_static_ring_assumptions)

theorem obligation_Shibata2018Uniform_static_ring_0_moves_at_model_iff : obligation_Shibata2018Uniform_static_ring_0_moves_at_model ↔
    obligation_Shibata2018Uniform_static_ring_0_moves (M := model_static_ring) (hassumptions := model_static_ring_assumptions) :=
  Iff.rfl

/-- `obligation_Shibata2018Uniform_static_ring_0_moves` at the generated sibling `model_static_ring_fifo`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Shibata2018Uniform_static_ring_0_moves_at_model_static_ring_fifo : Prop :=
  obligation_Shibata2018Uniform_static_ring_0_moves (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions)

theorem obligation_Shibata2018Uniform_static_ring_0_moves_at_model_static_ring_fifo_iff : obligation_Shibata2018Uniform_static_ring_0_moves_at_model_static_ring_fifo ↔
    obligation_Shibata2018Uniform_static_ring_0_moves (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions) :=
  Iff.rfl

/-- `obligation_Shibata2018Uniform_static_ring_1` at the variant's model `model_static_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Shibata2018Uniform_static_ring_1_at_model : Prop :=
  obligation_Shibata2018Uniform_static_ring_1 (M := model_static_ring) (hassumptions := model_static_ring_assumptions)

theorem obligation_Shibata2018Uniform_static_ring_1_at_model_iff : obligation_Shibata2018Uniform_static_ring_1_at_model ↔
    obligation_Shibata2018Uniform_static_ring_1 (M := model_static_ring) (hassumptions := model_static_ring_assumptions) :=
  Iff.rfl

/-- `obligation_Shibata2018Uniform_static_ring_1` at the generated sibling `model_static_ring_fifo`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Shibata2018Uniform_static_ring_1_at_model_static_ring_fifo : Prop :=
  obligation_Shibata2018Uniform_static_ring_1 (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions)

theorem obligation_Shibata2018Uniform_static_ring_1_at_model_static_ring_fifo_iff : obligation_Shibata2018Uniform_static_ring_1_at_model_static_ring_fifo ↔
    obligation_Shibata2018Uniform_static_ring_1 (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions) :=
  Iff.rfl

/-- `obligation_Shibata2018Uniform_static_ring_1_moves` at the variant's model `model_static_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Shibata2018Uniform_static_ring_1_moves_at_model : Prop :=
  obligation_Shibata2018Uniform_static_ring_1_moves (M := model_static_ring) (hassumptions := model_static_ring_assumptions)

theorem obligation_Shibata2018Uniform_static_ring_1_moves_at_model_iff : obligation_Shibata2018Uniform_static_ring_1_moves_at_model ↔
    obligation_Shibata2018Uniform_static_ring_1_moves (M := model_static_ring) (hassumptions := model_static_ring_assumptions) :=
  Iff.rfl

/-- `obligation_Shibata2018Uniform_static_ring_1_moves` at the generated sibling `model_static_ring_fifo`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Shibata2018Uniform_static_ring_1_moves_at_model_static_ring_fifo : Prop :=
  obligation_Shibata2018Uniform_static_ring_1_moves (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions)

theorem obligation_Shibata2018Uniform_static_ring_1_moves_at_model_static_ring_fifo_iff : obligation_Shibata2018Uniform_static_ring_1_moves_at_model_static_ring_fifo ↔
    obligation_Shibata2018Uniform_static_ring_1_moves (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Shibata2018Uniform_static_ring_0` at the variant's model `model_static_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Shibata2018Uniform_static_ring_0_at_model : Prop :=
  obligation_lb_Shibata2018Uniform_static_ring_0 (M := model_static_ring) (hassumptions := model_static_ring_assumptions)

theorem obligation_lb_Shibata2018Uniform_static_ring_0_at_model_iff : obligation_lb_Shibata2018Uniform_static_ring_0_at_model ↔
    obligation_lb_Shibata2018Uniform_static_ring_0 (M := model_static_ring) (hassumptions := model_static_ring_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Shibata2018Uniform_static_ring_0` at the generated sibling `model_static_ring_fifo`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Shibata2018Uniform_static_ring_0_at_model_static_ring_fifo : Prop :=
  obligation_lb_Shibata2018Uniform_static_ring_0 (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions)

theorem obligation_lb_Shibata2018Uniform_static_ring_0_at_model_static_ring_fifo_iff : obligation_lb_Shibata2018Uniform_static_ring_0_at_model_static_ring_fifo ↔
    obligation_lb_Shibata2018Uniform_static_ring_0 (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Shibata2018Uniform_static_ring_1` at the variant's model `model_static_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Shibata2018Uniform_static_ring_1_at_model : Prop :=
  obligation_lb_Shibata2018Uniform_static_ring_1 (M := model_static_ring) (hassumptions := model_static_ring_assumptions)

theorem obligation_lb_Shibata2018Uniform_static_ring_1_at_model_iff : obligation_lb_Shibata2018Uniform_static_ring_1_at_model ↔
    obligation_lb_Shibata2018Uniform_static_ring_1 (M := model_static_ring) (hassumptions := model_static_ring_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Shibata2018Uniform_static_ring_1` at the generated sibling `model_static_ring_fifo`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Shibata2018Uniform_static_ring_1_at_model_static_ring_fifo : Prop :=
  obligation_lb_Shibata2018Uniform_static_ring_1 (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions)

theorem obligation_lb_Shibata2018Uniform_static_ring_1_at_model_static_ring_fifo_iff : obligation_lb_Shibata2018Uniform_static_ring_1_at_model_static_ring_fifo ↔
    obligation_lb_Shibata2018Uniform_static_ring_1 (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_moves_static_ring` at the variant's model `model_static_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_moves_static_ring_at_model : Prop :=
  obligation_optimal_moves_static_ring (M := model_static_ring) (hassumptions := model_static_ring_assumptions)

theorem obligation_optimal_moves_static_ring_at_model_iff : obligation_optimal_moves_static_ring_at_model ↔
    obligation_optimal_moves_static_ring (M := model_static_ring) (hassumptions := model_static_ring_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_moves_static_ring` at the generated sibling `model_static_ring_fifo`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_moves_static_ring_at_model_static_ring_fifo : Prop :=
  obligation_optimal_moves_static_ring (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions)

theorem obligation_optimal_moves_static_ring_at_model_static_ring_fifo_iff : obligation_optimal_moves_static_ring_at_model_static_ring_fifo ↔
    obligation_optimal_moves_static_ring (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_static_ring` at the variant's model `model_static_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_static_ring_at_model : Prop :=
  obligation_optimal_time_static_ring (M := model_static_ring) (hassumptions := model_static_ring_assumptions)

theorem obligation_optimal_time_static_ring_at_model_iff : obligation_optimal_time_static_ring_at_model ↔
    obligation_optimal_time_static_ring (M := model_static_ring) (hassumptions := model_static_ring_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_static_ring` at the generated sibling `model_static_ring_fifo`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_static_ring_at_model_static_ring_fifo : Prop :=
  obligation_optimal_time_static_ring (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions)

theorem obligation_optimal_time_static_ring_at_model_static_ring_fifo_iff : obligation_optimal_time_static_ring_at_model_static_ring_fifo ↔
    obligation_optimal_time_static_ring (M := model_static_ring_fifo) (hassumptions := model_static_ring_fifo_assumptions) :=
  Iff.rfl

end Claims.uniform_deployment_graphs
