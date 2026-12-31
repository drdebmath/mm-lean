module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Ring

@[expose] public section

/-!
# The rows of the variant `ring` of the family `dispersion`, bound to its model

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

/-- `obligation_Augustine2018Tradeoffs_ring_0` at the variant's model `model_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Augustine2018Tradeoffs_ring_0_at_model : Prop :=
  obligation_Augustine2018Tradeoffs_ring_0 (M := model_ring) (hassumptions := model_ring_assumptions)

theorem obligation_Augustine2018Tradeoffs_ring_0_at_model_iff : obligation_Augustine2018Tradeoffs_ring_0_at_model ↔
    obligation_Augustine2018Tradeoffs_ring_0 (M := model_ring) (hassumptions := model_ring_assumptions) :=
  Iff.rfl

/-- `obligation_Kshemkalyani2025Almost_ring_1` at the variant's model `model_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kshemkalyani2025Almost_ring_1_at_model : Prop :=
  obligation_Kshemkalyani2025Almost_ring_1 (M := model_ring) (hassumptions := model_ring_assumptions)

theorem obligation_Kshemkalyani2025Almost_ring_1_at_model_iff : obligation_Kshemkalyani2025Almost_ring_1_at_model ↔
    obligation_Kshemkalyani2025Almost_ring_1 (M := model_ring) (hassumptions := model_ring_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Kshemkalyani2019Efficient_ring_0` at the variant's model `model_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Kshemkalyani2019Efficient_ring_0_at_model : Prop :=
  obligation_lb_Kshemkalyani2019Efficient_ring_0 (M := model_ring) (hassumptions := model_ring_assumptions)

theorem obligation_lb_Kshemkalyani2019Efficient_ring_0_at_model_iff : obligation_lb_Kshemkalyani2019Efficient_ring_0_at_model ↔
    obligation_lb_Kshemkalyani2019Efficient_ring_0 (M := model_ring) (hassumptions := model_ring_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Augustine2018Tradeoffs_ring_1` at the variant's model `model_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Augustine2018Tradeoffs_ring_1_at_model : Prop :=
  obligation_lb_Augustine2018Tradeoffs_ring_1 (M := model_ring) (hassumptions := model_ring_assumptions)

theorem obligation_lb_Augustine2018Tradeoffs_ring_1_at_model_iff : obligation_lb_Augustine2018Tradeoffs_ring_1_at_model ↔
    obligation_lb_Augustine2018Tradeoffs_ring_1 (M := model_ring) (hassumptions := model_ring_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_memory_ring` at the variant's model `model_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_memory_ring_at_model : Prop :=
  obligation_optimal_memory_ring (M := model_ring) (hassumptions := model_ring_assumptions)

theorem obligation_optimal_memory_ring_at_model_iff : obligation_optimal_memory_ring_at_model ↔
    obligation_optimal_memory_ring (M := model_ring) (hassumptions := model_ring_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_ring` at the variant's model `model_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_ring_at_model : Prop :=
  obligation_optimal_time_ring (M := model_ring) (hassumptions := model_ring_assumptions)

theorem obligation_optimal_time_ring_at_model_iff : obligation_optimal_time_ring_at_model ↔
    obligation_optimal_time_ring (M := model_ring) (hassumptions := model_ring_assumptions) :=
  Iff.rfl

end Claims.dispersion
