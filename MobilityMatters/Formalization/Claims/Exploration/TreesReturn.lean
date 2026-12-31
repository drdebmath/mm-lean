module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `trees_return` of the family `exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Exploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration
-- The survey's problem `exploration`: Graph exploration by a single agent
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section trees_return
-- Variant "Trees, exploration with return".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, topology = tree. -/
def assumptions_trees_return : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("topology", "tree")]

/-- **Survey result [Diks2004Tree]** (role "introductory"), on the variant "Trees, exploration with return", under the assumptions direction = undirected, dynamics = static, topology = tree: - agents, memory O(\\log^2 n), time -. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Diks2004Tree_trees_return_0 (M : Model) (hassumptions : M.assumptions = assumptions_trees_return) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (Nat.log2 (M.size w) ^ 2))) (Bound.finite)

/-- **Survey result [Ambuhl2011Tree]** (role "best"), on the variant "Trees, exploration with return", under the assumptions direction = undirected, dynamics = static, topology = tree: - agents, memory O(\\log n), time -.  Also works when ports are only circularly ordered. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Ambuhl2011Tree_trees_return_1 (M : Model) (hassumptions : M.assumptions = assumptions_trees_return) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.finite)

/-- **Survey lower bound [Diks2004Tree]** on the measure `memory`: at least \\Omega(\\log n).  Bottleneck: pigeonhole on start nodes.   -/
-- The precondition: every $n$-node tree.
-- The precondition: deterministic.
-- The precondition: holds even if the agent knows the tree up to its start node, so knowing $n$ does not help.
def obligation_lb_Diks2004Tree_trees_return_0 (M : Model) (hassumptions : M.assumptions = assumptions_trees_return) : Prop :=
  NeedsOmega M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.size w))

/-- **Survey optimality**: the measure `memory` of the variant "Trees, exploration with return" is tight.  $\\Theta(\\log n)$ bits. -/
-- Read on the admitted instances (`ThetaBoundT`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
def obligation_optimal_memory_trees_return (M : Model) (hassumptions : M.assumptions = assumptions_trees_return) : Prop :=
  ThetaBoundT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.finite) (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.size w))

-- **Survey optimality**: the measure `time` of the variant "Trees, exploration with return" is unknown.  Time not stated in the abstracts read.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end trees_return

end exploration

end Claims
