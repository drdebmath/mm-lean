module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `recolourable_trees` of the family `exploration-recolourable`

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

section recolourable_trees
-- Variant "Recolourable nodes on trees".

/-- The variant's assumptions, as the survey records them: colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, network = tree, ports = none, recolouring = unrestricted, termination = return, view = neighbours. -/
def assumptions_recolourable_trees : Assumptions :=
  [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"), ("memory", "oblivious"), ("network", "tree"), ("ports", "none"), ("recolouring", "unrestricted"), ("termination", "return"), ("view", "neighbours")]

/-- **Survey result [Hiraoka2026Block]** (role "best"), on the variant "Recolourable nodes on trees", under the assumptions colouring = uniform, direction = undirected, dynamics = static, memory = oblivious, network = tree, ports = none, recolouring = unrestricted, termination = return, view = neighbours: - agents, 3 colours, memory 0, time O(n).  Conditions the survey records for this result: the same algorithm explores every simple cycle.  Theorem 3. Introductory and current best. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Hiraoka2026Block_recolourable_trees_0 (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_trees) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 3)) (Bound.exact 0) (Bound.bigO (fun w => M.size w))

/-- **Survey lower bound [Hiraoka2026Block]** on the measure `colours`: at least 3.  Bottleneck: indistinguishable starts.   -/
-- The precondition: the path $P_3$ on three nodes, every start node (Lemma 4).
-- The precondition: case analysis of all two-colour rules: each loops, stops early or lets two starts reach the same configuration.
-- [Hiraoka2026Block] Lemma 4, p. 6: "The path P_3 cannot be explored with at most two
-- colors."  Read uniformly: no algorithm with at most two colours explores every tree.
-- The per-instance shape is false: one instance alone may need fewer colours
-- (`lb_Hiraoka2026Block_recolourable_trees_0_false`).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 6796).
def obligation_lb_Hiraoka2026Block_recolourable_trees_0 (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_trees) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

/-- **Survey lower bound [Bojko2022Dual]** on the measure `time`: at least \\Omega(n).  Bottleneck: every node visited.   -/
-- The precondition: trivial: any agent must visit all $n$ nodes (stated for trees in [Bojko2022Dual]).
def obligation_lb_Bojko2022Dual_recolourable_trees_1 (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_trees) : Prop :=
  NeedsOmegaTime M (fun w => M.size w)

/-- **Survey optimality**: the measure `colours` of the variant "Recolourable nodes on trees" is tight.  Exactly 3 (counting $c_0$). -/
def obligation_optimal_colours_recolourable_trees (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_trees) : Prop :=
  ColourComplexityIs M 3

/-- **Survey optimality**: the measure `memory` of the variant "Recolourable nodes on trees" is tight.  Zero bits. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_optimal_memory_recolourable_trees (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_trees) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 3)) (Bound.exact 0) (Bound.bigO (fun w => M.size w))

/-- **Survey optimality**: the measure `time` of the variant "Recolourable nodes on trees" is tight.  $\\Theta(n)$. -/
-- Read on the admitted instances (`ThetaBoundTimeT`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
def obligation_optimal_time_recolourable_trees (M : Model) (hassumptions : M.assumptions = assumptions_recolourable_trees) : Prop :=
  ThetaBoundTimeT M (Bound.finite) (Bound.atMost (fun _ => 3)) (Bound.exact 0) (Bound.bigO (fun w => M.size w)) (fun w => M.size w)

end recolourable_trees

end exploration_recolourable

end Claims
