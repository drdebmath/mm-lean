module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `static_ring` of the family `uniform-deployment-graphs`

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

section static_ring
-- Variant "Asynchronous unidirectional rings".

/-- The variant's assumptions, as the survey records them: direction = directed, dynamics = static, faults = none, goal = exact, initial = dispersed, topology = ring. -/
def assumptions_static_ring : Assumptions :=
  [("direction", "directed"), ("dynamics", "static"), ("faults", "none"), ("goal", "exact"), ("initial", "dispersed"), ("topology", "ring")]

/-- **Survey result [Shibata2018Uniform]** (role "best"), on the variant "Asynchronous unidirectional rings", under the assumptions direction = directed, dynamics = static, faults = none, goal = exact, initial = dispersed, topology = ring: - agents, memory O(k\\log n), time \\Theta(n).  Conditions the survey records for this result: $k$ or $n$ known.  Introductory and current best, as reported by [Shibata2022Almost] (Table 1, Result 1); not read. Knowing $n$ and knowing $k$ are equivalent on static rings.  The survey also records the moves of this result as \\Theta(kn); the model measures the rounds and the moves apart (`Model.onMoves`), so the other obligation `obligation_Shibata2018Uniform_static_ring_0_moves` states the claim for it. -/
def obligation_Shibata2018Uniform_static_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_static_ring) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => M.size w))

/-- **Survey result [Shibata2018Uniform]** (role "best"), on the variant "Asynchronous unidirectional rings", under the assumptions direction = directed, dynamics = static, faults = none, goal = exact, initial = dispersed, topology = ring: - agents, memory O(k\\log n), moves \\Theta(kn).  Conditions the survey records for this result: $k$ or $n$ known.  Introductory and current best, as reported by [Shibata2022Almost] (Table 1, Result 1); not read. Knowing $n$ and knowing $k$ are equivalent on static rings.  The survey also records the time of this result as \\Theta(n); the model measures the rounds and the moves apart (`Model.onMoves`), so the other obligation `obligation_Shibata2018Uniform_static_ring_0_time` states the claim for it. -/
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the edge traversals of all agents), not the rounds.
def obligation_Shibata2018Uniform_static_ring_0_moves (M : Model) (hassumptions : M.assumptions = assumptions_static_ring) : Prop :=
  ClaimT M.onMoves Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => (M.team w * M.size w)))

/-- **Survey result [Shibata2018Uniform]** (role "other"), on the variant "Asynchronous unidirectional rings", under the assumptions direction = directed, dynamics = static, faults = none, goal = exact, initial = dispersed, topology = ring: - agents, memory O(\\log n), time O(n\\log k).  Conditions the survey records for this result: $k$ or $n$ known.  Less memory at the price of a $\\log k$ factor in time, as reported by [Shibata2022Almost] (Table 1, Result 2); not read.  The survey also records the moves of this result as \\Theta(kn); the model measures the rounds and the moves apart (`Model.onMoves`), so the other obligation `obligation_Shibata2018Uniform_static_ring_1_moves` states the claim for it. -/
def obligation_Shibata2018Uniform_static_ring_1 (M : Model) (hassumptions : M.assumptions = assumptions_static_ring) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (M.size w * Nat.log2 (M.team w))))

/-- **Survey result [Shibata2018Uniform]** (role "other"), on the variant "Asynchronous unidirectional rings", under the assumptions direction = directed, dynamics = static, faults = none, goal = exact, initial = dispersed, topology = ring: - agents, memory O(\\log n), moves \\Theta(kn).  Conditions the survey records for this result: $k$ or $n$ known.  Less memory at the price of a $\\log k$ factor in time, as reported by [Shibata2022Almost] (Table 1, Result 2); not read.  The survey also records the time of this result as O(n\\log k); the model measures the rounds and the moves apart (`Model.onMoves`), so the other obligation `obligation_Shibata2018Uniform_static_ring_1_time` states the claim for it. -/
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the edge traversals of all agents), not the rounds.
def obligation_Shibata2018Uniform_static_ring_1_moves (M : Model) (hassumptions : M.assumptions = assumptions_static_ring) : Prop :=
  ClaimT M.onMoves Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (M.team w * M.size w)))

/-- **Survey lower bound [Shibata2018Uniform]** on the measure `moves`: at least \\Omega(kn).  Bottleneck: distance.   -/
-- The precondition: as reported by [Shibata2022Almost] (Section 2 and Table 1); not read.
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the edge traversals of all agents), not the rounds.
-- The lower bound is a worst case **for every team** (reviewed table
-- `EVERY_TEAM_MOVES`, `NeedsOmegaTimeEveryTeam`): every size and every team
-- `k ≤ (1 - 1/r) n` from some team on, for every `r` (the precondition `k ≤ pn`,
-- `p < 1`, of [Shibata2022Almost] Theorem 3).
def obligation_lb_Shibata2018Uniform_static_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_static_ring) : Prop :=
  ∀ r : ℕ, NeedsOmegaTimeEveryTeam M.onMoves (fun w => M.team w * M.size w) (fun w => M.size w ≤ r * (M.size w - M.team w))

/-- **Survey lower bound [Shibata2018Uniform]** on the measure `time`: at least \\Omega(n).  Bottleneck: distance.   -/
-- The precondition: as reported by [Shibata2022Almost]; not read.
def obligation_lb_Shibata2018Uniform_static_ring_1 (M : Model) (hassumptions : M.assumptions = assumptions_static_ring) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w)

-- **Survey optimality**: the measure `memory` of the variant "Asynchronous unidirectional rings" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `moves` of the variant "Asynchronous unidirectional rings" is tight.  $\\Theta(kn)$, as reported. -/
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the edge traversals of all agents), not the rounds.
-- The lower bound is a worst case **for every team** (reviewed table
-- `EVERY_TEAM_MOVES`, `NeedsOmegaTimeEveryTeam`): every size and every team
-- `k ≤ (1 - 1/r) n` from some team on, for every `r` (the precondition `k ≤ pn`,
-- `p < 1`, of [Shibata2022Almost] Theorem 3).
def obligation_optimal_moves_static_ring (M : Model) (hassumptions : M.assumptions = assumptions_static_ring) : Prop :=
  (ClaimT M.onMoves Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => (M.team w * M.size w)))) ∧ ∀ r : ℕ, NeedsOmegaTimeEveryTeam M.onMoves (fun w => M.team w * M.size w) (fun w => M.size w ≤ r * (M.size w - M.team w))

/-- **Survey optimality**: the measure `time` of the variant "Asynchronous unidirectional rings" is tight.  $\\Theta(n)$, as reported. -/
def obligation_optimal_time_static_ring (M : Model) (hassumptions : M.assumptions = assumptions_static_ring) : Prop :=
  ThetaBoundTimeT M Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => M.size w)) (fun w => M.size w)

end static_ring

end uniform_deployment_graphs

end Claims
