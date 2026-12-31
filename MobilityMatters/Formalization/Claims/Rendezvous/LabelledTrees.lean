module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `labelled_trees` of the family `rendezvous`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Rendezvous.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace rendezvous
-- The survey's problem `rendezvous`: Rendezvous
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section labelled_trees
-- Variant "Labelled agents in trees".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = finite, ids = unique, timing = sync, topology = tree. -/
def assumptions_labelled_trees : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "finite"), ("ids", "unique"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Dessmark2006Deterministic]** (role "best"), on the variant "Labelled agents in trees", under the assumptions direction = undirected, dynamics = static, graph-size = finite, ids = unique, timing = sync, topology = tree: - agents, memory -, time O(n+\\log \\lambda).  Conditions the survey records for this result: agents know that the graph is a tree, but not its size.  Introductory and current best (Theorem 2.2), with arbitrary delay: explore by depth-first search, go to the central node or the central edge, and on a central edge run Procedure Extend-Labels, which meets on $K_2$ within $2\\log\\lambda+6$ rounds. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Dessmark2006Deterministic_labelled_trees_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled_trees) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w + (Nat.log2 (M.minLabel w) + 1))))

/-- **Survey lower bound [Dessmark2006Deterministic]** on the measure `time`: at least \\Omega(n+\\log \\lambda).  Bottleneck: distance.   -/
-- The precondition: Theorem 2.3: two stars of $n/2-1$ leaves whose centres are joined, agents at the centres, for the $\\Omega(n)$ part; the two-node argument for the $\\Omega(\\log\\lambda)$ part.
-- The precondition: holds even with simultaneous start.
-- The bound is in the labels or the initial distance: it is stated with the
-- growth clause (`NeedsOmegaTimeT M`), instances on which the bound itself grows.
-- The lower bound is a sum of terms in different parameters (`n` and `log λ`):
-- one growth clause for the sum is met by the distance alone, so each term is
-- stated on its own, the label term on the instances of at most two nodes
-- ([Dessmark2006Deterministic] Thm 2.3 proves it on the two-node graph; reviewed
-- table `SUM_LOWER_TERMS`, defect queue item 17).
def obligation_lb_Dessmark2006Deterministic_labelled_trees_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled_trees) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w) ∧ NeedsOmegaTimeT M (fun w => (Nat.log2 (M.minLabel w) + 1)) (fun w => M.size w ≤ 2)

-- **Survey optimality**: the measure `memory` of the variant "Labelled agents in trees" is unknown.  Memory is unbounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Labelled agents in trees" is tight.  $\\Theta(n+\\log \\lambda)$. -/
-- The bound is in the labels or the initial distance: it is stated with the
-- growth clause (`ThetaBoundTimeT M`), instances on which the bound itself grows.
-- The lower bound is a sum of terms in different parameters (`n` and `log λ`):
-- one growth clause for the sum is met by the distance alone, so each term is
-- stated on its own, the label term on the instances of at most two nodes
-- ([Dessmark2006Deterministic] Thm 2.3 proves it on the two-node graph; reviewed
-- table `SUM_LOWER_TERMS`, defect queue item 17).
def obligation_optimal_time_labelled_trees (M : Model) (hassumptions : M.assumptions = assumptions_labelled_trees) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w + (Nat.log2 (M.minLabel w) + 1)))) ∧ (NeedsOmegaTimeT M (fun w => M.size w) ∧ NeedsOmegaTimeT M (fun w => (Nat.log2 (M.minLabel w) + 1)) (fun w => M.size w ≤ 2))

end labelled_trees

end rendezvous

end Claims
