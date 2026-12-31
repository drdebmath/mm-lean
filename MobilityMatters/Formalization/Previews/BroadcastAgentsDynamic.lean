module

public import MobilityMatters.Formalization.Framework.GraphQuantities
public import MobilityMatters.Formalization.TeamFromInstance.WorstCaseOn
public import MobilityMatters.Assemble.BroadcastAgentsQuantities
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.Dynamic
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicBipartite
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicHypercube
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicGrid

@[expose] public section

/-!
# Statement preview: the dynamic variants of `broadcast-agents` (task #49, step 2a, 16 Nov 2026)

NOT GENERATED. The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/BroadcastAgents/{Dynamic,DynamicBipartite,DynamicHypercube,DynamicGrid}.lean`,
namespace `Claims.broadcast_agents`, for the 7 entries the coordinator approved (APPROVAL #49,
notes of 15 Nov 2026, decisions D1-D7). They are written here in the namespace
`Previews.broadcast_agents` so that they do not clash with the generated names. Each is a
statement only: no proof is given (status STATED ONLY).

**Counting.** The papers count the **ignorant** agents `k`; the model's team (`teamAt`, `team`)
is `k + 1`, the source agent included, as in the existing rows.

**Quantities.** The rows B1-B3 and A4 take an extra explicit argument `(Q : GraphQuantities M)`
(D1, `Formalization/Framework/GraphQuantities.lean`); the intended instantiation is
`broadcastQuantities axes_<v> familyGoal` (`Assemble/BroadcastAgentsQuantities.lean`), checked to
typecheck at the end of this file.

**Pages.** [Das2026Broadcast] is cited by the printed page of the HAL version with the PDF page
(`p. N (printed; PDF p. N+1)`), since the existing rows cite PDF pages; the arXiv papers
[Moses2025Broadcast] and [Moses2026Broadcasting] have printed page = PDF page.

| entry | source | Lean | status |
|---|---|---|---|
| dynamic, lower bound 1 (`min_v deg(v)`) | [Moses2025Broadcast] Thm 11, p. 23 | `obligation_lb_Moses2025Broadcast_dynamic_0` | STATED ONLY |
| dynamic, lower bound 2 (`|B|`) | [Moses2025Broadcast] Thm 12, Cor 13, p. 24 | `obligation_lb_Moses2025Broadcast_dynamic_1` | STATED ONLY |
| dynamic, lower bound 3 (time `⌈D/2⌉`) | [Moses2026Broadcasting] Lemma 22, p. 9 | `obligation_lb_Moses2026Broadcasting_dynamic_0` | STATED ONLY |
| dynamic, optimality agents (`n - 1` worst case) | [Das2026Broadcast] Obs 3.4 p. 7, Thm 6.1 p. 17 | `obligation_optimal_agents_dynamic` | STATED ONLY |
| dynamic-bipartite, optimality agents (`n - 3`) | [Das2026Broadcast] Lemma 6.2 p. 18, Obs 3.3 p. 7, Lemma 6.3 / Thm 6.3 p. 19 | `obligation_optimal_agents_dynamic_bipartite` | STATED ONLY |
| dynamic-hypercube, optimality agents (`n/2` to `n - 3`) | [Das2026Broadcast] Thm 6.4 p. 20, Lemma 6.2 p. 18, remark p. 22 | `obligation_optimal_agents_dynamic_hypercube` | STATED ONLY |
| dynamic-grid, optimality agents (square grid; `2 × b` grid) | [Das2026Broadcast] Lemma 6.2, Lemma 5.5 / Thm 5.3 p. 16, Thms 5.1-5.2 pp. 11-12 | `obligation_optimal_agents_dynamic_grid` | STATED ONLY |
| the optimality rows A1-A3 are the conjunctions of the existing rows | -- | `obligation_optimal_agents_dynamic_iff` etc. | PROVED (`Iff.rfl`) |
| dynamic, Thm 25 of [Moses2026Broadcasting] (several source agents) | [Moses2026Broadcasting] Thm 25, p. 10 | none | NOT STATED (report-only, D6: the model has one source agent) |
| dynamic, "no characterisation is known" | survey note | none (the open row `open_dynamic_broadcast_agents_0` stays) | NOT STATED (report-only, D7) |
| dynamic-hypercube, the exact value for `j ≥ 4` | [Das2026Broadcast] p. 22 | none (the open row `open_dynamic_hypercube_broadcast_agents_0` stays) | NOT STATED (report-only, D7) |
-/

namespace Previews

open MobilityMatters.Formalization

namespace broadcast_agents

/-! ## The variant `dynamic` -/

/-- **Survey lower bound [Moses2025Broadcast]** on the measure `agents`: at least
\\min_v \\deg(v). Bottleneck: adversarial edge changes.
Source: [Moses2025Broadcast] **Theorem 11, p. 23**: "Given a 3-vertex-connected graph
G = (V, E) with minimum degree δ, Broadcast is unsolvable with k ≤ δ − 2 ignorant agents."
`k ≤ δ − 2` ignorant agents is a team of at most `δ − 1`, that is `teamAt < δ`.
Preconditions: a 3-vertex-connected graph (`Q.vertexConnected 3`); the adversary connects the
source agent's node `s` to the rest only through a path `s u r` of two empty nodes and a spanning
tree of `G − {u, s}`, so every ignorant agent is at least three edges away.
Per instance, from **every** dispersed start: in the paper the adversary picks the source's
node `s`, but the proof uses only `deg(s) ≥ δ` (two empty neighbours of `s`, then an empty
neighbour `r` of `u`), which holds wherever `s` is; so the statement is stronger than the
paper's (APPROVAL D4). -/
def obligation_lb_Moses2025Broadcast_dynamic_0 (M : Model) (Q : GraphQuantities M)
    (hassumptions : M.assumptions = Claims.broadcast_agents.assumptions_dynamic) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, Q.vertexConnected 3 w → M.teamAt alg w < Q.minDegree w →
    ¬ M.Solves alg w

/-- **Survey lower bound [Moses2025Broadcast]** on the measure `agents`: at least |B|.
Bottleneck: adversarial edge changes.
Source: [Moses2025Broadcast] **Theorem 12, p. 24**: "If a graph G has a matching bond with m
edges, then the adversary has a winning strategy when there are initially ≤ k1 ignorant agents
and ≤ k2 source agents for any k1 + k2 ≤ m − 1", and **Corollary 13, p. 24**: "If a graph G has
a matching bond with m edges, then the adversary has a winning strategy for ≤ k ignorant agents
when k ≤ m − 2." With one source agent (`k2 = 1`), `k ≤ m − 2` ignorant agents is a team of at
most `m − 1`, that is `teamAt < m`.
Preconditions: `B` a bond of pairwise disjoint edges (a minimal cut that is a matching); the
ignorant agents on one side, the source agent on the other (built into `Q.sourceBond`: the
largest such bond of the start, `0` if none); the adversary removes every edge of `B` with an
agent at an endpoint. -/
def obligation_lb_Moses2025Broadcast_dynamic_1 (M : Model) (Q : GraphQuantities M)
    (hassumptions : M.assumptions = Claims.broadcast_agents.assumptions_dynamic) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, M.teamAt alg w < Q.sourceBond w → ¬ M.Solves alg w

/-- **Survey lower bound [Moses2026Broadcasting]** on the measure `time`: at least
\\lceil D/2 \\rceil. Bottleneck: distance.
Source: [Moses2026Broadcasting] **Lemma 22, p. 9**: "On any graph G and for any number of agents
k, the time for Agents to win BROADCAST(G, k) is at least r/2, where r is the longest shortest
distance between a knowledgeable and ignorant agent at the beginning." The time is a whole number
of rounds, so `≥ r/2` is `≥ ⌈r/2⌉ = (r + 1) / 2`; `r` is `Q.sourceDistance` (one source agent).
Preconditions: the adversary places a source agent and an ignorant agent at distance `D`; holds
whenever the agents win (`Solves`, with a uniform time bound `timeBounded`).
NOT STATED (report-only, D6): Theorem 25, p. 10 (several source agents, the `y`-set-diameter);
the model has one source agent. -/
def obligation_lb_Moses2026Broadcasting_dynamic_0 (M : Model) (Q : GraphQuantities M)
    (hassumptions : M.assumptions = Claims.broadcast_agents.assumptions_dynamic) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, M.Solves alg w → M.timeBounded alg w →
    (Q.sourceDistance w + 1) / 2 ≤ M.time alg w

/-- **Survey optimality**: the measure `agents` of the variant "Dynamic graph, any topology" is
tight. $n - 1$ in the worst case over graphs with $n$ nodes; for a given graph the least number
lies between 2 and $n - 1$ and no characterisation is known.
The conjunction of the existing rows `obligation_Das2026Broadcast_dynamic_0` and
`obligation_lb_Das2026Broadcast_dynamic_0` (APPROVAL D7).
Upper side: [Das2026Broadcast] **Observation 3.4, p. 7 (printed; PDF p. 8)**: "k ≥ n − 2 ignorant
agents starting from distinct nodes of the network, can always solve the broadcast problem"
(`n − 1` agents with the source). Lower side: **Theorem 6.1, p. 17 (printed; PDF p. 18)**: on
`K_n` broadcast is solvable iff `k ≥ n − 2`, so `n − 1` agents in the worst case over the graphs
with `n` nodes (`NeedsAgentsWorst`). The paper states no single sentence "n − 1 in the worst case
over all n-node graphs"; it is Observation 3.4 and Theorem 6.1 together.
The per-graph clause: "at least 2" is the model's team of at least two (`two_le`, `InstanceOk`),
"at most `n − 1`" is the upper conjunct. NOT STATED (report-only, D7): "no characterisation is
known" (the open row `open_dynamic_broadcast_agents_0` stays). -/
def obligation_optimal_agents_dynamic (M : Model)
    (hassumptions : M.assumptions = Claims.broadcast_agents.assumptions_dynamic) : Prop :=
  ClaimT M (Bound.atLeast (fun w => (M.size w - 1))) (Bound.finite) (Bound.finite) (Bound.finite) ∧
    NeedsAgentsWorst M (fun w => (M.size w - 1))

/-! ## The variant `dynamic_bipartite` -/

/-- **Survey optimality**: the measure `agents` of the variant "Dynamic bipartite graphs" is
tight. Exactly $n - 3$ in the worst case (complete bipartite graphs).
The conjunction of the existing rows `obligation_Das2026Broadcast_dynamic_bipartite_0` and
`obligation_lb_Das2026Broadcast_dynamic_bipartite_0` (APPROVAL D7).
Upper side: [Das2026Broadcast] **Lemma 6.2, p. 18 (printed; PDF p. 19)**: on `K_{p,q}`,
`p, q ≥ 3`, broadcast can be solved if `k ≥ n − 4` (any distinct placement), with
**Observation 3.3, p. 7 (printed; PDF p. 8)** (sufficiency passes to connected spanning
subgraphs). Lower side: **Lemma 6.3 and Theorem 6.3, p. 19 (printed; PDF p. 20)**: on `K_{p,q}`,
`p, q ≥ 3`, broadcast cannot be solved if `k < n − 4`; `n − 4` ignorant agents is `n − 3`
agents. -/
def obligation_optimal_agents_dynamic_bipartite (M : Model)
    (hassumptions : M.assumptions = Claims.broadcast_agents.assumptions_dynamic_bipartite) :
    Prop :=
  ClaimT M (Bound.atLeast (fun w => (M.size w - 3))) (Bound.finite) (Bound.finite) (Bound.finite) ∧
    NeedsAgentsWorst M (fun w => (M.size w - 3))

/-! ## The variant `dynamic_hypercube` -/

/-- **Survey optimality**: the measure `agents` of the variant "Dynamic hypercubes" is tight.
$\\Theta(n)$ both, but the exact number is open for $j \\ge 4$: between $n/2$ and $n - 3$.
The conjunction of the existing rows `obligation_Das2026Broadcast_dynamic_hypercube_0` and
`obligation_lb_Das2026Broadcast_dynamic_hypercube_0` (APPROVAL D7); `Θ(n)` follows from the two
sides, nothing beyond the record is asserted.
Upper side: [Das2026Broadcast] **Lemma 6.2, p. 18 (printed; PDF p. 19)** with **Observation 3.3,
p. 7 (printed; PDF p. 8)** (`n − 4` ignorant agents, `n − 3` agents). Lower side: **Theorem 6.4,
p. 20 (printed; PDF p. 21)**: on `H_d`, `d > 2`, at least `k = n/2 − 1` ignorant agents are
necessary (`n/2` agents). **p. 22 (printed; PDF p. 23)**: "For hypercubes of higher dimensions
d ≥ 4, we have a lower bound of k = n/2 − 1 agents from Theorem 6.4 and an upper bound of
k ≥ n − 4 (from Lemma 6.2)."
NOT STATED (report-only, D7): the exact value for `j ≥ 4` (the open row
`open_dynamic_hypercube_broadcast_agents_0` stays). -/
def obligation_optimal_agents_dynamic_hypercube (M : Model)
    (hassumptions : M.assumptions = Claims.broadcast_agents.assumptions_dynamic_hypercube) :
    Prop :=
  ClaimT M (Bound.atLeast (fun w => (M.size w - 3))) (Bound.finite) (Bound.finite) (Bound.finite) ∧
    NeedsAgentsWorst M (fun w => (M.size w / 2))

/-! ## The variant `dynamic_grid` -/

/-- **Survey optimality**: the measure `agents` of the variant "Dynamic grids" is tight.
$\\Theta(n)$ both; the difference is $2\\sqrt n - 5$ agents on the square grid, and one agent on
a $2 \\times b$ grid.
**Square grid** (the conjunction of the existing rows `obligation_Das2026Broadcast_dynamic_grid_0`
and `obligation_lb_Das2026Broadcast_dynamic_grid_0`): upper side [Das2026Broadcast] **Lemma 6.2,
p. 18 (printed; PDF p. 19)** with **Observation 3.3, p. 7 (printed; PDF p. 8)** (grids are
bipartite; `n − 3` agents); lower side **Lemma 5.5 and Theorem 5.3, p. 16 (printed; PDF p. 17)**
(fewer than `(a − 1)(b − 1)` ignorant agents fail; `(√n − 1)² + 1` agents on the square grid).
`(n − 3) − ((√n − 1)² + 1) = 2√n − 5`.
**`2 × b` grid** (the class `Q.twoRowGrid`, `n = 2b`, APPROVAL D2): upper side **Theorem 5.2,
p. 12 (printed; PDF p. 13)**: "If G is a 2 × L grid graph, then broadcast is solvable for k ≥ L"
(`b + 1 = n/2 + 1` agents); lower side **Theorem 5.1, p. 11 (printed; PDF p. 12)**: "If G is
2 × L grid graph, then broadcast is unsolvable for k < L − 1" (the adversary puts all ignorant
agents in one row; `b = n/2` agents needed in the worst case over the starts,
`NeedsAgentsWorstOn`). The difference is one agent. -/
def obligation_optimal_agents_dynamic_grid (M : Model) (Q : GraphQuantities M)
    (hassumptions : M.assumptions = Claims.broadcast_agents.assumptions_dynamic_grid) : Prop :=
  ClaimT M (Bound.atLeast (fun w => (M.size w - 3))) (Bound.finite) (Bound.finite) (Bound.finite) ∧
    NeedsAgentsWorst M (fun w => (((Nat.sqrt (M.size w) - 1) ^ 2) + 1)) ∧
    ClaimTOn M Q.twoRowGrid (Bound.atLeast (fun w => (M.size w / 2 + 1))) (Bound.finite)
      (Bound.finite) (Bound.finite) ∧
    NeedsAgentsWorstOn M Q.twoRowGrid (fun w => (M.size w / 2))

/-! ## Checks: the optimality rows restate the existing rows -/

theorem obligation_optimal_agents_dynamic_iff (M : Model)
    (h : M.assumptions = Claims.broadcast_agents.assumptions_dynamic) :
    obligation_optimal_agents_dynamic M h ↔
      Claims.broadcast_agents.obligation_Das2026Broadcast_dynamic_0 M h ∧
        Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_0 M h := Iff.rfl

theorem obligation_optimal_agents_dynamic_bipartite_iff (M : Model)
    (h : M.assumptions = Claims.broadcast_agents.assumptions_dynamic_bipartite) :
    obligation_optimal_agents_dynamic_bipartite M h ↔
      Claims.broadcast_agents.obligation_Das2026Broadcast_dynamic_bipartite_0 M h ∧
        Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_bipartite_0 M h := Iff.rfl

theorem obligation_optimal_agents_dynamic_hypercube_iff (M : Model)
    (h : M.assumptions = Claims.broadcast_agents.assumptions_dynamic_hypercube) :
    obligation_optimal_agents_dynamic_hypercube M h ↔
      Claims.broadcast_agents.obligation_Das2026Broadcast_dynamic_hypercube_0 M h ∧
        Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_hypercube_0 M h := Iff.rfl

theorem obligation_optimal_agents_dynamic_grid_iff (M : Model) (Q : GraphQuantities M)
    (h : M.assumptions = Claims.broadcast_agents.assumptions_dynamic_grid) :
    obligation_optimal_agents_dynamic_grid M Q h ↔
      (Claims.broadcast_agents.obligation_Das2026Broadcast_dynamic_grid_0 M h ∧
        Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_grid_0 M h ∧
        ClaimTOn M Q.twoRowGrid (Bound.atLeast (fun w => (M.size w / 2 + 1))) (Bound.finite)
          (Bound.finite) (Bound.finite) ∧
        NeedsAgentsWorstOn M Q.twoRowGrid (fun w => (M.size w / 2))) := Iff.rfl

/-! ## The intended instantiation typechecks (D1) -/

section Intended

open MobilityMatters.Survey.BroadcastAgents.Models
open MobilityMatters.Assemble.BroadcastAgents

example : Prop :=
  obligation_lb_Moses2025Broadcast_dynamic_0 model_dynamic
    (broadcastQuantities axes_dynamic familyGoal) model_dynamic_assumptions

example : Prop :=
  obligation_lb_Moses2025Broadcast_dynamic_1 model_dynamic
    (broadcastQuantities axes_dynamic familyGoal) model_dynamic_assumptions

example : Prop :=
  obligation_lb_Moses2026Broadcasting_dynamic_0 model_dynamic
    (broadcastQuantities axes_dynamic familyGoal) model_dynamic_assumptions

example : Prop := obligation_optimal_agents_dynamic model_dynamic model_dynamic_assumptions

example : Prop :=
  obligation_optimal_agents_dynamic_bipartite model_dynamic_bipartite
    model_dynamic_bipartite_assumptions

example : Prop :=
  obligation_optimal_agents_dynamic_hypercube model_dynamic_hypercube
    model_dynamic_hypercube_assumptions

example : Prop :=
  obligation_optimal_agents_dynamic_grid model_dynamic_grid
    (broadcastQuantities axes_dynamic_grid familyGoal) model_dynamic_grid_assumptions

end Intended

end broadcast_agents

end Previews
