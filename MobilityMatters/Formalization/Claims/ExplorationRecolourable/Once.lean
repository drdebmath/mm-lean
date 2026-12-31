module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `once` of the family `exploration-recolourable`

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

section once
-- Variant "Once-colourable nodes, any graph".

/-- The variant's assumptions, as the survey records them: colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, ports = none, recolouring = once, termination = return, view = neighbours. -/
def assumptions_once : Assumptions :=
  [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"), ("memory", "oblivious"), ("ports", "none"), ("recolouring", "once"), ("termination", "return"), ("view", "neighbours")]

/-- **Survey result [Bockenhauer2023Inports]** (role "best"), on the variant "Once-colourable nodes, any graph", under the assumptions colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, ports = none, recolouring = once, termination = return, view = neighbours: - agents, n colours, memory 0, time -.  Introductory and current best (Theorem 3, DepthFirstSearch): every newly visited node gets a colour larger than all its coloured neighbours, so the predecessor is always identifiable. Time not analysed. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Bockenhauer2023Inports_once_0 (M : Model) (hassumptions : M.assumptions = assumptions_once) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun w => M.size w)) (Bound.exact 0) (Bound.finite)

/-- **Survey lower bound [Bockenhauer2023Inports]** on the measure `colours`: at least n.  Bottleneck: predecessor identification.   -/
-- The precondition: uniform algorithm: it must explore all graphs, $n$ unknown (Theorem 4; stated as $n-1$ without $c_0$).
-- The precondition: for every $n$ there is an $n$-node graph on which the algorithm uses $n$ colours; the proof forces the agent along a path of a larger graph that it cannot tell from the small one.
-- The precondition: also holds for bipartite graphs up to one colour: $n-1$ (as summarised in [Takahashi2025Recolorable]).
-- [Bockenhauer2023Inports] Theorem 4, p. 15: an algorithm that explores all graphs uses, for
-- every n, at least n - 1 colours (n with `c_0`) on some graph of size n.  The colours are those
-- used on the instance (`coloursAt`), since no finite palette serves every size.
-- The per-instance shape is false: one instance alone may need fewer colours
-- (`lb_Bockenhauer2023Inports_once_0_false`).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 6795).
def obligation_lb_Bockenhauer2023Inports_once_0 (M : Model) (hassumptions : M.assumptions = assumptions_once) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w ∧ M.Solves alg w) → ∀ n : ℕ, 1 ≤ n → ∃ w : M.World, M.size w = n ∧ n ≤ M.coloursAt alg w

/-- **Survey optimality**: the measure `colours` of the variant "Once-colourable nodes, any graph" is tight.  Exactly $n$ (counting $c_0$). -/
-- Upper half: [Bockenhauer2023Inports] Theorem 3, p. 12 (n - 1 colours, n with `c_0`).  Lower half:
-- Theorem 4, p. 15, per size: an oblivious algorithm that explores every graph uses, for every
-- n ≥ 2, at least n colours (`c_0` included) on some graph of size n.
-- The statement is the conjunction of: the uniform lower half written here, the uniform lower half written here.
def obligation_optimal_colours_once (M : Model) (hassumptions : M.assumptions = assumptions_once) : Prop :=
  (∃ alg : M.Algo, ∀ w, M.admits alg w ∧ M.Solves alg w ∧ M.coloursAt alg w ≤ M.size w ∧ M.bits alg w = 0) ∧ ∀ alg : M.Algo, (∀ w, M.admits alg w ∧ M.Solves alg w) → (∀ w, M.bits alg w = 0) → ∀ n : ℕ, 2 ≤ n → ∃ w, M.size w = n ∧ n ≤ M.coloursAt alg w

/-- **Survey optimality**: the measure `memory` of the variant "Once-colourable nodes, any graph" is tight.  Zero bits. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_optimal_memory_once (M : Model) (hassumptions : M.assumptions = assumptions_once) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun w => M.size w)) (Bound.exact 0) (Bound.finite)

-- **Survey optimality**: the measure `time` of the variant "Once-colourable nodes, any graph" is unknown.  Time not studied.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: For graphs of circumference $\\mathrm{circ}(G) \\le g$, close the gap between $\\min(2g-2, n)$ and $\\min(2g, n)$ colours [Bockenhauer2023Inports].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end once

end exploration_recolourable

end Claims
