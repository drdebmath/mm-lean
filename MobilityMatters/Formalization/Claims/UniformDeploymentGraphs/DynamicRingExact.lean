module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_ring_exact` of the family `uniform-deployment-graphs`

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

section dynamic_ring_exact
-- Variant "Dynamic rings, all agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = 1-interval, faults = none, goal = exact, initial = dispersed, timing = sync, topology = ring. -/
def assumptions_dynamic_ring_exact : Assumptions :=
  [("direction", "undirected"), ("dynamics", "1-interval"), ("faults", "none"), ("goal", "exact"), ("initial", "dispersed"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey lower bound [Shibata2022Almost]** on the measure `time`: at least \\text{impossible}.  Bottleneck: adversarial edge changes.   -/
-- The precondition: whenever $k$ divides $n$ (Theorem 1).
-- The precondition: take a run with no missing edge and the last agent to stop; in a second run the adversary removes the edge in front of that agent during its last $n/2k$ rounds, in which no other agent sees it, so the others stop as before and it stops in the wrong place.
-- The precondition: holds even for agents that know $n$ and $k$, agree on the clockwise direction, count the agents on their node and carry tokens.
-- [Shibata2022Almost], Theorem 1, p. 4 (proof p. 5): "In dynamic rings, agents cannot
-- solve the uniform deployment problem to require that every adjacent distance between
-- two adjacent agents should be n/k when n is divisible by k."  The class of the
-- record, `k` divides `n`, is a class of instances; the statement is the uniform one
-- on that class: no algorithm meets the goal on every instance of the class it
-- covers.  The adversary also chooses the start: a dispersed start that is already
-- uniform (always so when `k = n`) is solved at once, so the per-instance reading
-- would be false.  The fixed-`n`-and-`k` form for `2 ≤ k < n` is stronger; it is
-- proved in the library (`Impossibility.exact_impossible`) and is not this row.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 40).
def obligation_lb_Shibata2022Almost_dynamic_ring_exact_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring_exact) : Prop :=
  QuestionOnT M (fun w => M.team w ∣ M.size w) Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `memory` of the variant "Dynamic rings, all agents" is impossible.  Whenever $k$ divides $n$; this is why the task is relaxed to almost uniform deployment. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_memory_dynamic_ring_exact (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring_exact) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `moves` of the variant "Dynamic rings, all agents" is impossible.  Whenever $k$ divides $n$; this is why the task is relaxed to almost uniform deployment. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
-- The measure is the moves (`Model.onMoves`: the model read on its move
-- measure, the edge traversals of all agents), not the rounds.
def obligation_optimal_moves_dynamic_ring_exact (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring_exact) : Prop :=
  QuestionT M.onMoves Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Dynamic rings, all agents" is impossible.  Whenever $k$ divides $n$; this is why the task is relaxed to almost uniform deployment. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_time_dynamic_ring_exact (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring_exact) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

end dynamic_ring_exact

end uniform_deployment_graphs

end Claims
