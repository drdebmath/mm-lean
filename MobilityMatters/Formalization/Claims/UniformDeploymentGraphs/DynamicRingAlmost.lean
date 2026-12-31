module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_ring_almost` of the family `uniform-deployment-graphs`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/UniformDeploymentGraphs.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace uniform_deployment_graphs
-- The survey's problem `uniform-deployment-graphs`: Uniform deployment on graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section dynamic_ring_almost
-- Variant "Dynamic rings, all agents but one".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = 1-interval, faults = none, goal = almost, initial = dispersed, timing = sync, topology = ring. -/
def assumptions_dynamic_ring_almost : Assumptions :=
  [("direction", "undirected"), ("dynamics", "1-interval"), ("faults", "none"), ("goal", "almost"), ("initial", "dispersed"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [Shibata2022Almost]** (role "best"), on the variant "Dynamic rings, all agents but one", under the assumptions direction = undirected, dynamics = 1-interval, faults = none, goal = almost, initial = dispersed, timing = sync, topology = ring: - agents, memory O(k\\log n), time O(n\\log k).  Conditions the survey records for this result: $n$ known; agents agree on the clockwise direction; an agent counts the agents on its node (strong multiplicity detection); each agent carries one token, which it may leave on a node; agents exchange no messages.  Introductory and current best (Theorem 4, Section 3): each agent leaves its token at its start node and moves forward for $3n$ rounds. Either it goes once around the ring and reads the distances between tokens, from which all agents pick the same base node (one per period if the start is periodic), or missing edges have piled all agents on one node, which they detect by counting. Each agent then moves to its target relative to the base node; one agent may stay blocked, which almost uniform deployment allows.  The survey also records the moves of this result as O(kn); the model measures the rounds and the moves apart (`Model.onMoves`), so the other obligation `obligation_Shibata2022Almost_dynamic_ring_almost_0_moves` states the claim for it. -/
def obligation_Shibata2022Almost_dynamic_ring_almost_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring_almost) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => (M.size w * Nat.log2 (M.team w))))

/-- **Survey result [Shibata2022Almost]** (role "best"), on the variant "Dynamic rings, all agents but one", under the assumptions direction = undirected, dynamics = 1-interval, faults = none, goal = almost, initial = dispersed, timing = sync, topology = ring: - agents, memory O(k\\log n), moves O(kn).  Conditions the survey records for this result: $n$ known; agents agree on the clockwise direction; an agent counts the agents on its node (strong multiplicity detection); each agent carries one token, which it may leave on a node; agents exchange no messages.  Introductory and current best (Theorem 4, Section 3): each agent leaves its token at its start node and moves forward for $3n$ rounds. Either it goes once around the ring and reads the distances between tokens, from which all agents pick the same base node (one per period if the start is periodic), or missing edges have piled all agents on one node, which they detect by counting. Each agent then moves to its target relative to the base node; one agent may stay blocked, which almost uniform deployment allows.  The survey also records the time of this result as O(n\\log k); the model measures the rounds and the moves apart (`Model.onMoves`), so the other obligation `obligation_Shibata2022Almost_dynamic_ring_almost_0_time` states the claim for it. -/
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the edge traversals of all agents), not the rounds.
def obligation_Shibata2022Almost_dynamic_ring_almost_0_moves (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring_almost) : Prop :=
  ClaimT M.onMoves Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => (M.team w * M.size w)))

/-- **Survey result [Shibata2022Almost]** (role "other"), on the variant "Dynamic rings, all agents but one", under the assumptions direction = undirected, dynamics = 1-interval, faults = none, goal = almost, initial = dispersed, timing = sync, topology = ring: - agents, memory O(k\\log n), time O(n^2).  Conditions the survey records for this result: $k \\ge 4$ known, $n$ unknown; agents agree on the clockwise direction; an agent counts the agents on its node (strong multiplicity detection); each agent carries one token, which it may leave on a node; agents exchange no messages.  Theorem 5, Section 4: knowing $k$ instead of $n$ costs $O(n^2)$ rounds and moves; knowing $n$ and knowing $k$ are equivalent on static rings but not here.  The survey also records the moves of this result as O(n^2); the model measures the rounds and the moves apart (`Model.onMoves`), so the other obligation `obligation_Shibata2022Almost_dynamic_ring_almost_1_moves` states the claim for it. -/
def obligation_Shibata2022Almost_dynamic_ring_almost_1 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring_almost) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => (M.size w ^ 2)))

/-- **Survey result [Shibata2022Almost]** (role "other"), on the variant "Dynamic rings, all agents but one", under the assumptions direction = undirected, dynamics = 1-interval, faults = none, goal = almost, initial = dispersed, timing = sync, topology = ring: - agents, memory O(k\\log n), moves O(n^2).  Conditions the survey records for this result: $k \\ge 4$ known, $n$ unknown; agents agree on the clockwise direction; an agent counts the agents on its node (strong multiplicity detection); each agent carries one token, which it may leave on a node; agents exchange no messages.  Theorem 5, Section 4: knowing $k$ instead of $n$ costs $O(n^2)$ rounds and moves; knowing $n$ and knowing $k$ are equivalent on static rings but not here.  The survey also records the time of this result as O(n^2); the model measures the rounds and the moves apart (`Model.onMoves`), so the other obligation `obligation_Shibata2022Almost_dynamic_ring_almost_1_time` states the claim for it. -/
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the edge traversals of all agents), not the rounds.
def obligation_Shibata2022Almost_dynamic_ring_almost_1_moves (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring_almost) : Prop :=
  ClaimT M.onMoves Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => (M.size w ^ 2)))

/-- **Survey lower bound [Shibata2022Almost]** on the measure `moves`: at least \\Omega(kn).  Bottleneck: distance.   -/
-- The precondition: when $k \\le pn$ for a constant $p < 1$ (Theorem 3).
-- The precondition: already on a static ring, from a start with all agents close together, as in [Shibata2018Uniform].
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the edge traversals of all agents), not the rounds.
-- The lower bound is a worst case **for every team** (reviewed table
-- `EVERY_TEAM_MOVES`, `NeedsOmegaTimeEveryTeam`): every size and every team
-- `k ≤ (1 - 1/r) n` from some team on, for every `r` (the precondition `k ≤ pn`,
-- `p < 1`, of [Shibata2022Almost] Theorem 3).
def obligation_lb_Shibata2022Almost_dynamic_ring_almost_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring_almost) : Prop :=
  ∀ r : ℕ, NeedsOmegaTimeEveryTeam M.onMoves (fun w => M.team w * M.size w) (fun w => M.size w ≤ r * (M.size w - M.team w))

/-- **Survey lower bound [Shibata2022Almost]** on the measure `time`: at least \\Omega(n).  Bottleneck: distance.   -/
-- The precondition: Theorem 2.
-- The precondition: already on a static ring.
def obligation_lb_Shibata2022Almost_dynamic_ring_almost_1 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring_almost) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w)

-- **Survey optimality**: the measure `memory` of the variant "Dynamic rings, all agents but one" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `moves` of the variant "Dynamic rings, all agents but one" is tight.  $\\Theta(kn)$ moves when $n$ is known and $k \\le pn$. -/
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the edge traversals of all agents), not the rounds.
-- The lower bound is a worst case **for every team** (reviewed table
-- `EVERY_TEAM_MOVES`, `NeedsOmegaTimeEveryTeam`): every size and every team
-- `k ≤ (1 - 1/r) n` from some team on, for every `r` (the precondition `k ≤ pn`,
-- `p < 1`, of [Shibata2022Almost] Theorem 3).
def obligation_optimal_moves_dynamic_ring_almost (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring_almost) : Prop :=
  (ClaimT M.onMoves Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => (M.team w * M.size w)))) ∧ ∀ r : ℕ, NeedsOmegaTimeEveryTeam M.onMoves (fun w => M.team w * M.size w) (fun w => M.size w ≤ r * (M.size w - M.team w))

-- **Survey optimality**: the measure `time` of the variant "Dynamic rings, all agents but one" is near.  $O(n\\log k)$ against $\\Omega(n)$: a $\\log k$ factor.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is $O(n)$ time possible on a 1-interval connected ring? [Shibata2022Almost] reach $O(n\\log k)$ against $\\Omega(n)$ and leave the lower bound on time to future work.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Can almost uniform deployment be reached without chirality or without strong multiplicity detection [Shibata2022Almost]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end dynamic_ring_almost

end uniform_deployment_graphs

end Claims
