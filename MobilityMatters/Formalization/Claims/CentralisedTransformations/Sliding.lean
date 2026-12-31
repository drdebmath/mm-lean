module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `sliding` of the family `centralised-transformations`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CentralisedTransformations.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace centralised_transformations
-- The survey's problem `centralised-transformations`: Centralised transformations of modular robots
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section sliding
-- Variant "Rotation and sliding".

/-- The variant's assumptions, as the survey records them: mechanism = sliding. -/
def assumptions_sliding : Assumptions :=
  [("mechanism", "sliding")]

/-- The assumptions of the variant's **parallel-time** rows (reviewed table `PARALLEL_TIME_ROWS`): the variant's, with the measure `time` read as parallel time. -/
def assumptions_sliding_parallel : Assumptions :=
  assumptions_sliding ++ [("time", "parallel")]

/-- **Survey result [Michail2019Transformation]** (role "best"), on the variant "Rotation and sliding", under the assumptions mechanism = sliding: - agents, memory -, time O(n).  Introductory and current best; connectivity preserved.  The survey also records the moves of this result as O(n^2); the time is parallel time and the moves are sequential moves, read over two models (`model_sliding_parallel` and `model_sliding`, reviewed table `PARALLEL_TIME_ROWS`), so the other obligation `obligation_Michail2019Transformation_sliding_0_moves` states the claim for it. -/
-- The measure is **parallel time** (reviewed table `PARALLEL_TIME_ROWS`;
-- [Michail2019Transformation] §2 fn. 1 p. 6, §5.1 p. 32): the row is read over
-- `model_sliding_parallel`, not over `model_sliding`, whose time counts sequential moves.
def obligation_Michail2019Transformation_sliding_0 (M : Model) (hassumptions : M.assumptions = assumptions_sliding_parallel) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey result [Michail2019Transformation]** (role "best"), on the variant "Rotation and sliding", under the assumptions mechanism = sliding: - agents, memory -, moves O(n^2).  Introductory and current best; connectivity preserved.  The survey also records the time of this result as O(n); the time is parallel time and the moves are sequential moves, read over two models (`model_sliding_parallel` and `model_sliding`, reviewed table `PARALLEL_TIME_ROWS`), so the other obligation `obligation_Michail2019Transformation_sliding_0` states the claim for it. -/
def obligation_Michail2019Transformation_sliding_0_moves (M : Model) (hassumptions : M.assumptions = assumptions_sliding) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2)))

-- **Survey result [Almethen2020Pushing]** (role "other"), on the variant "Rotation and sliding", under the assumptions mechanism = sliding: - agents, memory -, moves O(n\\log n).  Conditions the survey records for this result: line-pushing mechanism: one move shifts a whole line of modules; the shape may disconnect.  A stronger mechanism; a suspected $\\Omega(n\\log n)$ lower bound is left open.
-- Not stated (reviewed result, hub task 178, ruling of 20 Nov 2026 item 6): the source's
-- mechanism is not on the axis.  [Almethen2020Pushing] Thm 40 (p.36-37), O(n log n) steps by
-- line pushing (abstract p.1: "push a whole line of entities, from 1 to n, in parallel in a
-- single time-step"); the `mechanism` axis offers rotations and slidings of one module only,
-- over which the row is false (Thm 18 of [Michail2019Transformation]: Θ(n²) single moves for
-- a ladder into a line).  Hub task 149 keeps the restatement (a line-pushing mechanism).

/-- **Survey lower bound [Michail2019Transformation]** on the measure `moves`: at least \\Omega(n^2).  Bottleneck: distance.   -/
-- The precondition: Theorem 18: transforming a ladder into a line.
-- The precondition: holds even without preserving connectivity.
def obligation_lb_Michail2019Transformation_sliding_0 (M : Model) (hassumptions : M.assumptions = assumptions_sliding) : Prop :=
  NeedsOmegaTimeT M (fun w => (M.size w ^ 2))

/-- **Survey lower bound [Michail2019Transformation]** on the measure `time`: at least \\Omega(n).  Bottleneck: distance.   -/
-- The precondition: Proposition 15 (arXiv version).
-- The precondition: connectivity is preserved.
-- The measure is **parallel time** (reviewed table `PARALLEL_TIME_ROWS`;
-- [Michail2019Transformation] §2 fn. 1 p. 6, §5.1 p. 32): the row is read over
-- `model_sliding_parallel`, not over `model_sliding`, whose time counts sequential moves.
def obligation_lb_Michail2019Transformation_sliding_1 (M : Model) (hassumptions : M.assumptions = assumptions_sliding_parallel) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w)

/-- **Survey optimality**: the measure `moves` of the variant "Rotation and sliding" is tight.  $\\Theta(n^2)$ moves. -/
def obligation_optimal_moves_sliding (M : Model) (hassumptions : M.assumptions = assumptions_sliding) : Prop :=
  ThetaBoundTimeT M Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2))) (fun w => (M.size w ^ 2))

/-- **Survey optimality**: the measure `time` of the variant "Rotation and sliding" is tight.  $\\Theta(n)$ parallel time. -/
-- The measure is **parallel time** (reviewed table `PARALLEL_TIME_ROWS`;
-- [Michail2019Transformation] §2 fn. 1 p. 6, §5.1 p. 32): the row is read over
-- `model_sliding_parallel`, not over `model_sliding`, whose time counts sequential moves.
def obligation_optimal_time_sliding (M : Model) (hassumptions : M.assumptions = assumptions_sliding_parallel) : Prop :=
  ThetaBoundTimeT M Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.size w)) (fun w => M.size w)

-- **Open question of the survey**: Prove the suspected $\\Omega(n\\log n)$ lower bound for universal transformations with line pushing [Almethen2020Pushing].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Distributed universal transformations with line pushing [Almethen2020Pushing].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end sliding

end centralised_transformations

end Claims
