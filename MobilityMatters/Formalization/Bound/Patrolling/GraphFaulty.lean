module

public import MobilityMatters.Survey.Patrolling.Models.Assumptions.GraphFaulty
public import MobilityMatters.Assemble.Patrolling.MetricGraph

@[expose] public section

/-!
# The rows of the variant `graph_faulty` of the family `patrolling`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.patrolling

open MobilityMatters.Formalization
open MobilityMatters.Survey.Patrolling.Models

/-- `obligation_Czyzowicz2017Patrolmen_graph_faulty_0` at the variant's model `model_graph_faulty`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`).  The fault budget `f` is a parameter of the instance (`Instance.f`, with `f + 1 ≤ k`; `metricQuantities.faultBudget w = w.f`), not the survey's `f = 1`: [Czyzowicz2017Patrolmen] Theorem 3 (p.933) holds for every `f ≤ k − 1` and `k ≥ 2`, and the survey's `f = 1` is its instances with `w.f = 1`. -/
def obligation_Czyzowicz2017Patrolmen_graph_faulty_0_at_model : Prop :=
  obligation_Czyzowicz2017Patrolmen_graph_faulty_0 (M := model_graph_faulty) (hassumptions := model_graph_faulty_assumptions)
    (Q := MobilityMatters.Assemble.Patrolling.MetricGraph.metricQuantities)

theorem obligation_Czyzowicz2017Patrolmen_graph_faulty_0_at_model_iff : obligation_Czyzowicz2017Patrolmen_graph_faulty_0_at_model ↔
    obligation_Czyzowicz2017Patrolmen_graph_faulty_0 (M := model_graph_faulty) (hassumptions := model_graph_faulty_assumptions)
    (Q := MobilityMatters.Assemble.Patrolling.MetricGraph.metricQuantities) :=
  Iff.rfl

/-- `obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0` at the variant's model `model_graph_faulty`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`).  The fault budget `f` is a parameter of the instance (`Instance.f`, with `f + 1 ≤ k`; `metricQuantities.faultBudget w = w.f`), not the survey's `f = 1`: [Czyzowicz2017Patrolmen] Theorem 3 (p.933) holds for every `f ≤ k − 1` and `k ≥ 2`, and the survey's `f = 1` is its instances with `w.f = 1`. -/
def obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0_at_model : Prop :=
  obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0 (M := model_graph_faulty) (hassumptions := model_graph_faulty_assumptions)
    (Q := MobilityMatters.Assemble.Patrolling.MetricGraph.metricQuantities)

theorem obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0_at_model_iff : obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0_at_model ↔
    obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0 (M := model_graph_faulty) (hassumptions := model_graph_faulty_assumptions)
    (Q := MobilityMatters.Assemble.Patrolling.MetricGraph.metricQuantities) :=
  Iff.rfl

/-- `obligation_optimal_time_graph_faulty` at the variant's model `model_graph_faulty`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`).  The fault budget `f` is a parameter of the instance (`Instance.f`, with `f + 1 ≤ k`; `metricQuantities.faultBudget w = w.f`), not the survey's `f = 1`: [Czyzowicz2017Patrolmen] Theorem 3 (p.933) holds for every `f ≤ k − 1` and `k ≥ 2`, and the survey's `f = 1` is its instances with `w.f = 1`. -/
def obligation_optimal_time_graph_faulty_at_model : Prop :=
  obligation_optimal_time_graph_faulty (M := model_graph_faulty) (hassumptions := model_graph_faulty_assumptions)
    (Q := MobilityMatters.Assemble.Patrolling.MetricGraph.metricQuantities)

theorem obligation_optimal_time_graph_faulty_at_model_iff : obligation_optimal_time_graph_faulty_at_model ↔
    obligation_optimal_time_graph_faulty (M := model_graph_faulty) (hassumptions := model_graph_faulty_assumptions)
    (Q := MobilityMatters.Assemble.Patrolling.MetricGraph.metricQuantities) :=
  Iff.rfl

end Claims.patrolling
