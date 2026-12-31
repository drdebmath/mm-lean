module

public import MobilityMatters.Formalization.Claims.TreasureHunt.Labelled
public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.Framework.NatQuantity

@[expose] public section

/-!
# Statement preview: the time lower bound of `treasure-hunt/labelled` (task #52, step 2a, 16 Nov 2026)

NOT GENERATED. The exact definition `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/TreasureHunt/Labelled.lean`, namespace `Claims.treasure_hunt`, for the one
entry the coordinator approved (APPROVAL #52 (2/2), 15 Nov 2026). It is written here in the
namespace `Previews.treasure_hunt` so that it does not clash with the generated name. It is a
statement only: no proof is given (status STATED ONLY).

Intended model: `MobilityMatters.Survey.TreasureHunt.Models.model_labelled_ballEdges`
(`Survey/TreasureHunt/BallEdgesModel.lean`), which is `model_labelled` (by `rfl`) with the quantity
`q w = ballEdges w (srcRadius w)` = `e(r, G)`, `r` the radius of the graph from the source
(`Assemble/GraphAgents/TreasureQuantities.lean`).

| entry | source | Lean | status |
|---|---|---|---|
| labelled, lower bound 0 (time, `Ω(e(d))`) | [Bouchard2023Almost] Prop. 2.1, PDF p.6 | `obligation_lb_Bouchard2023Almost_labelled_0` | STATED ONLY |
| infinite-degrees, lower bound 0 and optimality time | [Pattanayak2024Treasure] Prop. 2.1, p.7 | none | NOT STATED (report-only, APPROVAL Q2: instances with nodes of infinite degree are not in the model) |
| advice, lower bound 0 | [Miller2015Tradeoffs] Thm 3.2, p.12 | none | NOT STATED (report-only, APPROVAL Q3: no `help = advice` model, defect 38; the bound counts advice bits, not memory) |
| advice, optimality time | [Miller2015Tradeoffs] | none | NOT STATED (report-only, APPROVAL Q4: `C` is the trade-off's parameter, not a time bound) |
| pebbles, lower bound 0 | [Gorain2022Pebble] Thm 3.1, p.23 | none | NOT STATED (report-only, APPROVAL Q3: no `help = pebbles` model, defect 38) |
-/

namespace Previews

open MobilityMatters.Formalization

namespace treasure_hunt

/-- **Survey lower bound [Bouchard2023Almost]** on the measure `time`, on the variant "Labelled
nodes, locally finite graphs": the survey writes "at least \\Omega(e(d))". Bottleneck: distance.
Preconditions: $e(d)$: edges with an endpoint at distance below $d$; holds for every algorithm on
some graphs.

Source: [Bouchard2023Almost], **Proposition 2.1**, PDF p.6: "For every treasure hunt algorithm A,
for every integer d > 1, for every integer m ≥ d and for every integer m ≤ x ≤ m², there exists a
graph G of radius d such that B_d(G, s) has Θ(m) nodes and Θ(x) edges and the cost incurred by A
to find the treasure located at some node at distance at most d from the source node s in graph G
is at least e(d, G) − 1." Here `e(k, G)` is the number of edges of `B_k(G, s)`, the edges "whose
at least one extremity is at distance smaller than k from" `s` (§1.2, PDF p.3), and the cost is "the
worst-case number of edge traversals performed by the agent until finding the treasure" (PDF p.3).

**Reading.** In Prop. 2.1, `d` is the **radius** of `G` from `s` (not the distance to the
treasure): the quantity is `e(r, G)`, `M.q w = ballEdges w (srcRadius w)` on the intended model.
Since `e(r) ≥ e(dist(s, treasure))`, this reading is the paper's and the stronger one. The model's
time is synchronous rounds, at least the number of edge traversals (idling is allowed), so a cost
of at least `e − 1` gives `e ≤ 1 · time + 1`: the constant `c = 1` works for the paper's single
hunter. The witnesses have `e(d, G) = Θ(x)` with `x` arbitrarily large, which is the `N ≤ f w` of
`NeedsOmegaTimeT`; this shape is chosen over `NeedsOmegaTime` (which asks for instances of size
`≥ N`) because the paper's family is indexed by the edge volume, the quantity of the bound itself.
(The paper's witnesses also have `1 + d + m` nodes, so `NeedsOmegaTime` would hold as well.)

Remark on the model: `model_labelled` has `team = any`, so a program may use `k` agents; the
paper's proposition is about one agent. For a fixed `k` the shape's constant may depend on the
program; this transfer is a reading of the model, not a statement of the paper.

Statement: every algorithm that solves every admitted instance of the model needs, on admitted
instances with arbitrarily large `e(r)`, a time of order at least `e(r)` (an unbounded time meets
the bound). Read on `model_labelled_ballEdges`. -/
def obligation_lb_Bouchard2023Almost_labelled_0 (M : Model.WithNat "ballEdgesBelowRadius")
    (hassumptions : M.assumptions = Claims.treasure_hunt.assumptions_labelled) : Prop :=
  NeedsOmegaTimeT M.toModel (fun w => M.q w)

end treasure_hunt

end Previews
