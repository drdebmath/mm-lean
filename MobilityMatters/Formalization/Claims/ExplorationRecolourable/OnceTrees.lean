module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `once_trees` of the family `exploration-recolourable`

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

section once_trees
-- Variant "Once-colourable nodes on trees".

/-- The variant's assumptions, as the survey records them: colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, network = tree, ports = none, recolouring = once, termination = return, view = neighbours. -/
def assumptions_once_trees : Assumptions :=
  [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"), ("memory", "oblivious"), ("network", "tree"), ("ports", "none"), ("recolouring", "once"), ("termination", "return"), ("view", "neighbours")]

/-- **Survey result [Bockenhauer2023Inports]** (role "best"), on the variant "Once-colourable nodes on trees", under the assumptions colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, network = tree, ports = none, recolouring = once, termination = return, view = neighbours: - agents, 4 colours, memory 0, time -.  Introductory and current best (Theorem 1, TreeExploration): a node at depth $j$ gets colour $(j \\bmod 3)+1$; the agent prefers uncoloured neighbours, otherwise returns to the parent (the unique neighbour of the previous colour), and stops at the only node of colour 1 with no neighbour of colour 3, the start. Time not analysed. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Bockenhauer2023Inports_once_trees_0 (M : Model) (hassumptions : M.assumptions = assumptions_once_trees) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 4)) (Bound.exact 0) (Bound.finite)

/-- **Survey lower bound [Bockenhauer2023Inports]** on the measure `colours`: at least 4.  Bottleneck: predecessor identification.   -/
-- The precondition: the path on seven nodes started at an end (Theorem 2; stated as 3 without $c_0$).
-- The precondition: an uncoloured node cannot be told from the node two steps back, and on the way back two nodes at distance two must differ.
-- [Bockenhauer2023Inports] Theorem 2, p. 8 (3 colours without `c_0`, 4 with it), read
-- uniformly: no algorithm with at most three colours is correct on every tree.
-- The per-instance shape is false: one instance alone may need fewer colours
-- (`lb_Bockenhauer2023Inports_once_trees_0_false`, `Survey/ExplorationRecolourable/OnceTrees.lean`).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 6794).
def obligation_lb_Bockenhauer2023Inports_once_trees_0 (M : Model) (hassumptions : M.assumptions = assumptions_once_trees) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Once-colourable nodes on trees" is tight.  Exactly 4 (counting $c_0$). -/
def obligation_optimal_colours_once_trees (M : Model) (hassumptions : M.assumptions = assumptions_once_trees) : Prop :=
  ColourComplexityIs M 4

/-- **Survey optimality**: the measure `memory` of the variant "Once-colourable nodes on trees" is tight.  Zero bits. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_optimal_memory_once_trees (M : Model) (hassumptions : M.assumptions = assumptions_once_trees) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 4)) (Bound.exact 0) (Bound.finite)

-- **Survey optimality**: the measure `time` of the variant "Once-colourable nodes on trees" is unknown.  Not analysed in the paper.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end once_trees

end exploration_recolourable

end Claims
