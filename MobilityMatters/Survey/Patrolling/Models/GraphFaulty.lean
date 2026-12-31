module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Patrolling.MetricGraph
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `graph_faulty` of the family `patrolling`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Patrolling.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "Graphs with faulty patrollers" of the family
`patrolling`, as the survey records them: `faults = crash`,
`movement = two-way`, `speeds = equal`. The axes the variant does not record
are the defaults of the family. The **fault budget** of the variant is
`f = 1`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_graph_faulty : SearchAxes where
  communication := .f2f
  faults := .crash
  speeds := .equal
  randomness := .deterministic
  domain := .graph
  exits := .one
  goal := .all
  robots := .any
  movement := .twoWay
  faultsBudget := 1
  faultsConsistent := by decide

/-- The **model** of the variant "Graphs with faulty patrollers" of the family
`patrolling`: the robots patrol a metric graph with up to `f` faulty robots
([Czyzowicz2017Patrolmen], §1.1, p.927): every point of the graph is visited,
in every window of the idle time, by at least `f + 1` distinct robots, scored
by the **idle time**.

The model is `Assemble.Patrolling.MetricGraph.model_graph_faulty_metric`
(routed by `VARIANT_MODELS`; it does not read the axes above); it is the model
the survey's claims of the variant are stated over.

**Routed to the metric model** (hub task 102, ruling of 2 Dec 2026; #57
D3/D7): the composed search model measured a fault-blind idle time on a point
set (one visitor instead of `f + 1` reliable visitors, and no edges, so
neither `|E|` nor `CPT(G)` could be read). The model is
`Assemble.Patrolling.MetricGraph.model_graph_faulty_metric`
(`VARIANT_MODELS`): finite connected simple graphs with positive edge lengths,
`k ≥ 1`, `f + 1 ≤ k`, 1-Lipschitz robots, and every point visited in every
window `[s, s + T]` by at least `f + 1` distinct robots; `|E|`, `CPT(G)` and
the Eulerian class are `MetricGraph.metricQuantities`. The axes above are the
survey's record and are not read by this model. Scope: simple graphs only (no
loops or parallel edges).

**The fault budget is a parameter of the instance.** The axes record the
survey's `f = 1` (`faultsBudget := 1`), but the metric model reads `f` from
the instance: `Instance.f`, with `f + 1 ≤ k`, and
`MetricGraph.metricQuantities.faultBudget w = w.f`. [Czyzowicz2017Patrolmen]
Theorem 3 (p.933) and Corollary 1 (p.934) take `f` as a parameter too ("at
most f of which are faulty, (f ≤ k − 1)"). The survey's `f = 1` is the
instances with `w.f = 1`; the rows are the paper's statements for every `f`.
-/
noncomputable def model_graph_faulty : Model :=
  MobilityMatters.Assemble.Patrolling.MetricGraph.model_graph_faulty_metric

end MobilityMatters.Survey.Patrolling.Models
