module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `once_known_n` of the family `exploration-recolourable`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ExplorationRecolourable.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration_recolourable
-- The survey's problem `exploration-recolourable`: Exploration of recolourable graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section once_known_n
-- Variant "Once-colourable nodes, $n$ known".

/-- The variant's assumptions, as the survey records them: colouring = uniform, direction = undirected, dynamics = static, knowledge = exact-n, memory = oblivious, ports = none, recolouring = once, termination = return, view = neighbours. -/
def assumptions_once_known_n : Assumptions :=
  [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"), ("knowledge", "exact-n"), ("memory", "oblivious"), ("ports", "none"), ("recolouring", "once"), ("termination", "return"), ("view", "neighbours")]

/-- **Survey result [Bockenhauer2023Inports]** (role "best"), on the variant "Once-colourable nodes, $n$ known", under the assumptions colouring = uniform, direction = undirected, dynamics = static, knowledge = exact-n, memory = oblivious, ports = none, recolouring = once, termination = return, view = neighbours: - agents, n-1 colours, memory 0, time -.  Conditions the survey records for this result: $n \\ge 5$.  Introductory and current best (Theorem 5, DFS$_n$; stated as $n-2$ without $c_0$): the last two nodes share a colour. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Bockenhauer2023Inports_once_known_n_0 (M : Model) (hassumptions : M.assumptions = assumptions_once_known_n) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun w => (M.size w - 1))) (Bound.exact 0) (Bound.finite)

/-- **Survey lower bound [Bockenhauer2023Inports]** on the measure `colours`: at least n-2.  Bottleneck: predecessor identification.   -/
-- The precondition: Theorem 6 (stated as $n-3$ without $c_0$).
-- The precondition: realised by cliques of $n-3$ nodes with two pendant leaves and a special node $s$.
-- [Bockenhauer2023Inports] Theorem 6, p. 20: an algorithm that explores all graphs of size n
-- uses at least n - 3 colours (n - 2 with `c_0`) on one of them.  The colours are those used on
-- the instance (`coloursAt`).
-- The per-instance shape is false: one instance alone may need fewer colours
-- (`lb_Bockenhauer2023Inports_once_known_n_0_false`).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 6813).
def obligation_lb_Bockenhauer2023Inports_once_known_n_0 (M : Model) (hassumptions : M.assumptions = assumptions_once_known_n) : Prop :=
  ∀ alg : M.Algo, ∀ n : ℕ, 1 ≤ n → (∀ w : M.World, M.size w = n → M.admits alg w ∧ M.Solves alg w) → ∃ w : M.World, M.size w = n ∧ n - 2 ≤ M.coloursAt alg w

/-- **Survey optimality**: the measure `colours` of the variant "Once-colourable nodes, $n$ known" is tight.  $n-2$ versus $n-1$: an additive gap of one colour. -/
-- The survey records a gap of one colour; the exact minimum is open.  Upper half:
-- [Bockenhauer2023Inports] Theorem 5, p. 17 (n - 2 colours, n - 1 with `c_0`, for n ≥ 5).  Lower
-- half: Theorem 6, p. 20 (n - 3 colours, n - 2 with `c_0`).
-- The statement is the conjunction of: the uniform lower half written here, the uniform lower half written here.
def obligation_optimal_colours_once_known_n (M : Model) (hassumptions : M.assumptions = assumptions_once_known_n) : Prop :=
  (∀ n : ℕ, 5 ≤ n → ∃ alg : M.Algo, (∃ w, M.size w = n) ∧ ∀ w, M.size w = n → M.admits alg w ∧ M.Solves alg w ∧ M.coloursAt alg w ≤ n - 1 ∧ M.bits alg w = 0) ∧ ∀ n : ℕ, 3 ≤ n → ∀ alg : M.Algo, (∀ w, M.size w = n → M.admits alg w ∧ M.Solves alg w) → (∀ w, M.size w = n → M.bits alg w = 0) → ∃ w, M.size w = n ∧ n - 2 ≤ M.coloursAt alg w

/-- **Survey optimality**: the measure `memory` of the variant "Once-colourable nodes, $n$ known" is tight.  Zero bits. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_optimal_memory_once_known_n (M : Model) (hassumptions : M.assumptions = assumptions_once_known_n) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun w => (M.size w - 1))) (Bound.exact 0) (Bound.finite)

-- **Survey optimality**: the measure `time` of the variant "Once-colourable nodes, $n$ known" is unknown.  Time not studied.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is the colour complexity with known $n$ equal to $n-2$ or $n-1$ [Bockenhauer2023Inports]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end once_known_n

end exploration_recolourable

end Claims
