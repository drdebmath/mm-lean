module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.Framework.SpanningTreeQuantities
public import MobilityMatters.Formalization.TeamFromInstance.OmegaEach

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `map_graphs` of the family `collision-free-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CollisionFreeExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace collision_free_exploration
-- The survey's problem `collision-free-exploration`: Collision-free exploration
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section map_graphs
-- Variant "Labelled graphs, with a map, any number of agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, knowledge = map, node-ids = labelled, start = simultaneous, timing = sync. -/
def assumptions_map_graphs : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "map"), ("node-ids", "labelled"), ("start", "simultaneous"), ("timing", "sync")]

/-- **Survey result [Czyzowicz2017Collisionfree]** (role "best"), on the variant "Labelled graphs, with a map, any number of agents", under the assumptions direction = undirected, dynamics = static, knowledge = map, node-ids = labelled, start = simultaneous, timing = sync: - agents, memory -, time O(n\\Delta^*).  Introductory and current best (Proposition 3.3, Theorem 3.4): explore a spanning tree of minimum degree as on trees. That tree is NP-hard to compute; one of degree at most $\\Delta^*+1$, computable in polynomial time, gives $n(\\Delta^*+1)$ rounds. Deciding whether the optimal time is at most a given number is NP-complete (Proposition 3.5). -/
-- Restated by review (hub task 7296, ruling of 26 Dec 2026): [Czyzowicz2017Collisionfree]
-- Proposition 3.3, p. 9 (printed; PDF p. 10): Network-Exploration gives collision-free
-- exploration strategies of length `n∆*(G)`: one algorithm, the time at most `n∆*` on every
-- instance, for every team `2 ≤ k ≤ n` of the model.  `Q` is free and pinned at
-- `model_map_graphs` with the genuine `∆*` (`ROW_BINDINGS`).  That the length is exactly `n∆*`
-- is `MapGraphsBound.proposition33`.  NOT STATED: Proposition 3.5 (NP-completeness).
def obligation_Czyzowicz2017Collisionfree_map_graphs_0 (M : Model) (Q : SpanningTreeQuantities M)
    (hassumptions : M.assumptions = assumptions_map_graphs) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite)
    (Bound.atMost (fun w => M.size w * Q.minSpanningTreeDegree w))

/-- **Survey lower bound [Czyzowicz2017Collisionfree]** on the measure `time`: at least \\Omega(n\\Delta^*).  Bottleneck: congestion at a node. -/
-- The precondition: $n$ agents, one on every node.
-- The precondition: the fractional relaxation of the linear program for a spanning tree of minimum degree bounds the number of rounds (Theorem 3.4).
-- Source: [Czyzowicz2017Collisionfree] Theorem 3.4, p. 9 (printed; PDF p. 10): "The
-- collision-free exploration time of any network G is Θ(n∆*(G))"; the lower half, proof
-- pp. 9-10 (printed; PDF pp. 10-11): no strategies of length at most `n(∆* − 3)/2` exist for
-- the `n` agents, and every strategy has length `Ω(n)`.
-- `∆*` (`Q.minSpanningTreeDegree`) is the integer maximum degree of a minimum degree spanning
-- tree (p. 8 (printed; PDF p. 9)).  The survey's precondition on the fractional relaxation of
-- the LP is the route of the proof (LP (6)-(9) and Claim [11]), not a quantity of the
-- statement.  Precondition "`n` agents, one on every node": `M.team w = M.size w`, the
-- `n`-agent placement.  Per instance, with one constant for every network (APPROVAL #62 R1):
-- every algorithm that solves an admitted instance with `n` agents within a uniform time
-- takes time at least `n∆* / c`.  `Q` is free: the row pinned at `model_map_graphs` with the
-- genuine `∆*` is
-- `Previews.collision_free_exploration.obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0_at_model`
-- (hub tasks 62, 185).
def obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0 (M : Model) (Q : SpanningTreeQuantities M)
    (hassumptions : M.assumptions = assumptions_map_graphs) : Prop :=
  NeedsOmegaTimeEachOn M (fun w => M.size w * Q.minSpanningTreeDegree w)
    (fun w => M.team w = M.size w)

/-- **Survey optimality**: the measure `colours` of the variant "Labelled graphs, with a map, any number of agents" is tight.  No pebbles. -/
-- "No pebbles." is the colour value zero (hub task 38, 14 Nov 2026): the
-- pebbles of this family are its colour measure, and the algorithm of the
-- source places none.  [Czyzowicz2017Collisionfree], p. 3: the agents "cannot communicate"; the model has no pebble.  Solved by Proposition 3.3 and Theorem 3.4, p. 10.
-- In a model of the variant without help every algorithm has zero pebble
-- colours, so the lower half is the count `0 ≤ colours` and the row says that
-- some algorithm meets the goal in every instance it admits; the time is in
-- the result and time rows of the variant, not here.
def obligation_optimal_colours_map_graphs (M : Model) (hassumptions : M.assumptions = assumptions_map_graphs) : Prop :=
  ColourComplexityIs M 0

/-- **Survey optimality**: the measure `time` of the variant "Labelled graphs, with a map, any number of agents" is tight.  $\\Theta(n\\Delta^*)$ for every graph. -/
-- Upper side: [Czyzowicz2017Collisionfree] Proposition 3.3, p. 9 (printed; PDF p. 10): with
-- Network-Exploration, the agents `λ1, …, λk`, `1 ≤ k ≤ n`, at pairwise different nodes, get
-- "collision-free exploration strategies of length n∆*(G)": one algorithm, the time at most
-- `n∆*` (exactly, `Bound.atMost`) on every instance, for every team.  It carries the `O(n∆*)`
-- of the result row, which stays unconstrained (APPROVAL #62 C4).
-- Lower side: Theorem 3.4, p. 9 (printed; PDF p. 10), proof pp. 9-10 (printed; PDF
-- pp. 10-11): `NeedsOmegaTimeEachOn` on the `n`-agent placement `M.team w = M.size w`, as in
-- `obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0` (APPROVAL #62 R3: the restriction
-- to `n` agents is on the lower side only).  `∆*` is integral (p. 8 (printed; PDF p. 9)); the
-- LP is the route of the lower-bound proof.  `Q` is free: the row pinned at
-- `model_map_graphs` with the genuine `∆*` is
-- `Previews.collision_free_exploration.obligation_optimal_time_map_graphs_at_model`
-- (hub tasks 62, 185).
def obligation_optimal_time_map_graphs (M : Model) (Q : SpanningTreeQuantities M)
    (hassumptions : M.assumptions = assumptions_map_graphs) : Prop :=
  ThetaBoundTimeEach M (Bound.finite) (Bound.finite) (Bound.finite)
    (Bound.atMost (fun w => M.size w * Q.minSpanningTreeDegree w))
    (fun w => M.size w * Q.minSpanningTreeDegree w) (fun w => M.team w = M.size w)

end map_graphs

end collision_free_exploration

end Claims
