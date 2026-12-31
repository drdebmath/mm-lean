module

public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Formalization.Framework.MetricPatrolQuantities

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `graph_faulty` of the family `patrolling`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Patrolling.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace patrolling
-- The survey's problem `patrolling`: Patrolling
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section graph_faulty
-- Variant "Graphs with faulty patrollers".

/-- The variant's assumptions, as the survey records them: faults = crash, movement = two-way, speeds = equal. -/
def assumptions_graph_faulty : Assumptions :=
  [("faults", "crash"), ("movement", "two-way"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2017Patrolmen]** (role "best"), on the variant "Graphs with faulty patrollers", under the assumptions faults = crash, movement = two-way, speeds = equal: - agents, memory -, time (f+1)\\,\\mathrm{CPT}(G)/k.  Introductory and current best: robots equally spaced along a Chinese Postman Tour (Theorem 3); equals $(f+1)|E|/k$ on Eulerian graphs (Corollary 1). For a segment with $f < k/2 - 1$ the paper gives a three-group strategy that is optimal for odd $f$ and almost optimal for even $f$ (Theorems 1 and 2). -/
-- Source: [Czyzowicz2017Patrolmen] (Algorithmica 79, 2017) Theorem 3, p. 933: "For any
-- connected graph G, and k ≥ 2 robots, at most f of which are faulty, (f ≤ k − 1), we have
-- that (f+1)|E|/k ≤ π^f_k(G) ≤ (f+1)CPT(G)/k"; the upper half (robots equally spaced
-- along a Chinese postman tour).  Model §1.1, pp. 926-927: a connected graph with
-- rectifiable edges, unit speed, up to f faulty robots; the idle time asks every point to
-- be visited in every window by a reliable robot, read as `f+1` distinct visitors.
-- Reading (hub tasks 57, 102): for every team `k ≥ 2`, one strategy for that team meets the
-- goal on every admitted instance with `2 ≤ k` and `f + 1 ≤ k` within
-- `(f+1)·CPT(G)/k`; the team is quantified before the strategy (segment precedent).
-- `CPT(G)` is `Q.cptLength`, `f` is `Q.faultBudget`: a parameter of the instance
-- (`Instance.f` at the pin), not the survey's `f = 1`, as in Theorem 3 (every
-- `f ≤ k − 1`).  `2 ≤ k` is Theorem 3's own hypothesis ("k ≥ 2 robots"); the paper
-- states nothing for `k = 1`.  `Q` is free: the row counts only at
-- its `_at_model` pin `Q := MetricGraph.metricQuantities` (`ROW_BINDINGS`).  Scope: simple
-- graphs (no loops or parallel edges); the survey's segment results (Theorems 1, 2) are
-- not this variant's rows.
def obligation_Czyzowicz2017Patrolmen_graph_faulty_0 (M : Model) (Q : MetricPatrolQuantities M)
    (hassumptions : M.assumptions = assumptions_graph_faulty) : Prop :=
  ∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite)
      (fun w => 2 ≤ M.team w ∧ Q.faultBudget w + 1 ≤ M.team w)
      (fun w => (((Q.faultBudget w : ℝ) + 1) * Q.cptLength w) / (M.team w : ℝ))

/-- **Survey lower bound [Czyzowicz2017Patrolmen]** on the measure `time`: at least (f+1)|E|/k.  Bottleneck: faulty reports.  Theorem 3 (lower bound, via Lemma 1). -/
-- The precondition: any connected graph, $k \\ge 2$, $f \\le k-1$.
-- The precondition: every point must be passed by at least $f+1$ robots within each idle window, else the adversary makes them all faulty.
-- Source: [Czyzowicz2017Patrolmen] Theorem 3, p. 933 (quoted at the result row), the lower
-- half, by Lemma 1, p. 932, applied to the set of all edges.  Preconditions: any connected
-- graph (the model's instances are connected), `k ≥ 2`, `f ≤ k − 1` (the domain).  The
-- survey's second precondition (every point passed by at least `f+1` robots within each
-- idle window) is the argument of Lemma 1 and the model's goal, not a hypothesis.  Read per
-- instance (`p = id`): the faulty set is inside `Solves`.  `|E|` is `Q.edgesLength`, `f` is
-- `Q.faultBudget` (a parameter of the instance, `Instance.f` at the pin, not the survey's
-- `f = 1`), `k` the instance's team.  `Q` is free: the row counts only at its
-- `_at_model` pin `Q := MetricGraph.metricQuantities` (`ROW_BINDINGS`).
def obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0 (M : Model) (Q : MetricPatrolQuantities M)
    (hassumptions : M.assumptions = assumptions_graph_faulty) : Prop :=
  RNeedsAt M (fun w => w) (fun w => 2 ≤ M.team w ∧ Q.faultBudget w + 1 ≤ M.team w)
      (fun w => (((Q.faultBudget w : ℝ) + 1) * Q.edgesLength w) / (M.team w : ℝ))

-- **Survey lower bound [Czyzowicz2017Patrolmen]** on the measure `time`: at least \\text{NP-hard}.  Bottleneck: combinatorial hardness.  Theorem 4: deciding whether the idle time equals $\\tfrac23|E|$ is NP-hard.
-- The precondition: $k = 3$ robots, at most one faulty.
-- The precondition: graphs with unit-length edges.
-- The precondition: reduction from 3-edge-colouring of cubic graphs.
-- Not stated in the real parameters (reviewed table `REAL_PARAM_VARIANTS`):
-- prose: `NP-hard`
-- The bound \\text{NP-hard} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Graphs with faulty patrollers" is tight.  Exact on Eulerian graphs; within a factor $\\mathrm{CPT}(G)/|E| \\le 2$ in general. -/
-- Sources: [Czyzowicz2017Patrolmen] Theorem 3, p. 933 (both halves) and Corollary 1,
-- p. 934: "For any connected Eulerian graph G, and k ≥ 2 robots, at most f of which are
-- faulty (f ≤ k − 1), we have that π^f_k(G) = (f+1)|E|/k."  The conjunction of (i) the
-- upper half `(f+1)·CPT(G)/k` for every team `k ≥ 2`, (ii) the lower half `(f+1)|E|/k` (the
-- lower row), (iii) Corollary 1: for every team `k ≥ 2`, a strategy meets the goal on every
-- admitted Eulerian instance within `(f+1)|E|/k`.  The survey's factor `CPT(G)/|E| ≤ 2` is
-- not stated in the paper and is not stated here (hub task 57, E4 (iv), report-only).
-- `f` is `Q.faultBudget`, a parameter of the instance (`Instance.f` at the pin), not the
-- survey's `f = 1`; `2 ≤ k` is the hypothesis of Theorem 3 and Corollary 1.
-- `Q` is free: the row counts only at its `_at_model` pin (`ROW_BINDINGS`).
def obligation_optimal_time_graph_faulty (M : Model) (Q : MetricPatrolQuantities M)
    (hassumptions : M.assumptions = assumptions_graph_faulty) : Prop :=
  (∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite)
      (fun w => 2 ≤ M.team w ∧ Q.faultBudget w + 1 ≤ M.team w)
      (fun w => (((Q.faultBudget w : ℝ) + 1) * Q.cptLength w) / (M.team w : ℝ))) ∧
  RNeedsAt M (fun w => w) (fun w => 2 ≤ M.team w ∧ Q.faultBudget w + 1 ≤ M.team w)
      (fun w => (((Q.faultBudget w : ℝ) + 1) * Q.edgesLength w) / (M.team w : ℝ)) ∧
  (∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite)
      (fun w => (2 ≤ M.team w ∧ Q.faultBudget w + 1 ≤ M.team w) ∧ Q.eulerian w)
      (fun w => (((Q.faultBudget w : ℝ) + 1) * Q.edgesLength w) / (M.team w : ℝ)))

-- **Open question of the survey**: Is the decision version of fault-tolerant patrolling in NP? With $k$ part of the input and integer edge lengths it is in PSPACE [Czyzowicz2017Patrolmen].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Optimal fault-tolerant patrolling of a segment when $f \\ge k/2 - 1$, and for even $f$ [Czyzowicz2017Patrolmen].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Approximation algorithms for the optimal idle time on general graphs [Czyzowicz2017Patrolmen].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end graph_faulty

end patrolling

end Claims
