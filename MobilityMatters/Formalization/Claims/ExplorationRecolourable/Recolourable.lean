module

public import MobilityMatters.Formalization.Framework.Omega
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `recolourable` of the family `exploration-recolourable`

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

section recolourable
-- Variant "Recolourable nodes, oblivious agent, any graph".

/-- The variant's assumptions, as the survey records them: colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, ports = none, recolouring = unrestricted, termination = return, view = neighbours. -/
def assumptions_recolourable : Assumptions :=
  [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"), ("memory", "oblivious"), ("ports", "none"), ("recolouring", "unrestricted"), ("termination", "return"), ("view", "neighbours")]

/-- **Survey result [Bockenhauer2023Inports]** (role "introductory"), on the variant "Recolourable nodes, oblivious agent, any graph", under the assumptions colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, ports = none, recolouring = unrestricted, termination = return, view = neighbours: - agents, 8 colours, memory 0, time -.  Theorem 11 (stated as 7 colours: the paper does not count $c_0$). Breadth-first: a node at depth $j$ gets label $(j \\bmod 3)+1$, in green or red according to the phase, plus a colour for deleted (finished) nodes. Never recolours a node back to $c_0$. Time not analysed. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Bockenhauer2023Inports_recolourable_0 (M : Model) (hassumptions : M.assumptions = assumptions_recolourable) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 8)) (Bound.exact 0) (Bound.finite)

/-- **Survey result [Takahashi2025Recolorable]** (role "best"), on the variant "Recolourable nodes, oblivious agent, any graph", under the assumptions colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, ports = none, recolouring = unrestricted, termination = return, view = neighbours: - agents, 6 colours, memory 0, time -.  Conditions the survey records for this result: recolouring back to $c_0$ allowed; seven colours without it (Note 1).  Theorem 1: *semi-DFS*, a depth-first search whose return path is kept an induced path, so that the predecessor of the head is its only neighbour on the path; colours init, path, fin, head1, head2, neigh. Time not analysed. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Takahashi2025Recolorable_recolourable_1 (M : Model) (hassumptions : M.assumptions = assumptions_recolourable) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 6)) (Bound.exact 0) (Bound.finite)

/-- **Survey lower bound [Hiraoka2026Block]** on the measure `colours`: at least 4.  Bottleneck: indistinguishable starts.   -/
-- The precondition: no single rule with at most three colours explores every subcubic pseudotree (graphs with maximum degree three and at most one cycle; Theorem 13).
-- The precondition: realised on a family of nine graphs with at most five nodes, among them $C_3$, $C_4$, $C_5$ and $K_{1,3}$.
-- The precondition: computer-assisted: the cases left after a hand reduction are refuted by a SAT solver with a DRAT-checked certificate.
-- The precondition: uses that two executions from different starts which reach the same configuration cannot both stop at their own start (Lemma 2).
-- [Hiraoka2026Block] Theorem 13, p. 15: "No single rule with at most three colors explores
-- every subcubic pseudotree" (computer-assisted).  Read uniformly over the graphs of the variant.
-- The per-instance shape is false: one instance alone may need fewer colours
-- (`lb_Hiraoka2026Block_recolourable_0_false`).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 6814).
def obligation_lb_Hiraoka2026Block_recolourable_0 (M : Model) (hassumptions : M.assumptions = assumptions_recolourable) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite

/-- **Survey lower bound [Bojko2022Dual]** on the measure `time`: at least \\Omega(n).  Bottleneck: every node visited.   -/
-- The precondition: trivial: any agent must visit all $n$ nodes (stated for trees in [Bojko2022Dual]).
def obligation_lb_Bojko2022Dual_recolourable_1 (M : Model) (hassumptions : M.assumptions = assumptions_recolourable) : Prop :=
  NeedsOmegaTime M (fun w => M.size w)

/-- **Survey optimality**: the measure `colours` of the variant "Recolourable nodes, oblivious agent, any graph" is tight.  Constant: between 4 and 6 colours (counting $c_0$); the exact value is open. -/
-- The survey records an interval: six colours suffice and three do not, for an
-- oblivious agent (zero bits); the exact value is open.  Upper half:
-- [Takahashi2025Recolorable], Theorem 1, p. 8 (six colours, any graph).  Lower half:
-- [Hiraoka2026Block], Theorem 13, p. 15 ("No single rule with at most three colors
-- explores every subcubic pseudotree"; computer-assisted), stated uniformly: no
-- oblivious algorithm with at most three colours meets the goal on every instance.
-- The statement is the conjunction of: `obligation_Takahashi2025Recolorable_recolourable_1`, the uniform lower half written here.
def obligation_optimal_colours_recolourable (M : Model) (hassumptions : M.assumptions = assumptions_recolourable) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 6)) (Bound.exact 0) (Bound.finite) ∧ QuestionT M Bound.finite (Bound.atMost (fun _ => 3)) (Bound.exact 0) Bound.finite

/-- **Survey optimality**: the measure `memory` of the variant "Recolourable nodes, oblivious agent, any graph" is tight.  Zero bits: the agent is oblivious. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_optimal_memory_recolourable (M : Model) (hassumptions : M.assumptions = assumptions_recolourable) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 6)) (Bound.exact 0) (Bound.finite)

-- **Survey optimality**: the measure `time` of the variant "Recolourable nodes, oblivious agent, any graph" is unknown.  No time bound is proved for any general-graph algorithm; only the trivial $\\Omega(n)$.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is the colour complexity of recolourable exploration of arbitrary graphs 4, 5 or 6 [Takahashi2025Recolorable] [Hiraoka2026Block]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Give a proof of the four-colour lower bound without computer assistance, or for a single graph [Hiraoka2026Block].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: How many moves does a constant-colour algorithm need on general graphs? No bound is known; for graphs whose blocks are cliques or triangle-free, five colours and $O(n\\Delta)$ moves suffice [Hiraoka2026Block].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: How many colours suffice if the agent has a constant number of bits, or even one bit, of memory, or may move at random [Bockenhauer2023Inports] [Takahashi2025Recolorable]?
-- Not stated.  The question is about agents with memory or with random moves, and the model
-- of the variant has neither (`model_recolourable`, zero bits).  The earlier reading, a number
-- c with `ColourComplexityIs M c`, follows from the six colours of [Takahashi2025Recolorable]
-- and says nothing about the question.

-- **Open question of the survey**: Does forbidding recolouring back to $c_0$ change the colour complexity, or only the algorithms [Takahashi2025Recolorable]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end recolourable

end exploration_recolourable

end Claims
