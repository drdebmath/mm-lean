module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tree_rooted` of the family `dispersion`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Dispersion.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace dispersion
-- The survey's problem `dispersion`: Dispersion
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section tree_rooted
-- Variant "Rooted trees".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, initial = rooted, timing = sync, topology = tree. -/
def assumptions_tree_rooted : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("initial", "rooted"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Augustine2018Tradeoffs]** (role "best"), on the variant "Rooted trees", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, initial = rooted, timing = sync, topology = tree: - agents, memory O(\\log n), time O(D^2).  Conditions the survey records for this result: $k = n$; knows $n$.  Introductory and current best; the full (arXiv) version improves the memory from $O(\\log n + \\Delta)$ in the conference version to $O(\\log n)$. -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Augustine2018Tradeoffs_tree_rooted_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_rooted) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (M.diameter w ^ 2))) alg

/-- **Survey result [Kshemkalyani2025Almost]** (role "other"), on the variant "Rooted trees", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, initial = rooted, timing = sync, topology = tree: - agents, memory O(\\log(k+\\Delta)), time O(k).  Inherited; better than $O(D^2)$ only when $k = o(D^2)$. -/
def obligation_Kshemkalyani2025Almost_tree_rooted_1 (M : Model) (hassumptions : M.assumptions = assumptions_tree_rooted) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => M.team w))

/-- **Survey lower bound [Disser2020General]** on the measure `time`: at least \\Omega(D^2).  Bottleneck: collaborative tree exploration.  Transferred from collaborative tree exploration (Theorem 2.5 of [Disser2020General]) by [Augustine2018Tradeoffs]; re-proven for the global model in [Kshemkalyani2022GlobalJ]. -/
-- The precondition: $k = n$: every node must be reached.
-- The precondition: deterministic.
-- The precondition: **existential in $D$**: the hard tree has height $D=\\lceil\\sqrt{\\log n}\\rceil$, so the bound is about $\\log n$ rounds; it is not shown for larger heights.
-- The precondition: proved for collaborative exploration with labelled nodes and global communication, so it holds for dispersion [Augustine2018Tradeoffs] [Kshemkalyani2022GlobalJ].
def obligation_lb_Disser2020General_tree_rooted_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_rooted) : Prop :=
  NeedsOmegaTimeT M (fun w => (M.diameter w ^ 2))

/-- **Survey lower bound [Augustine2018Tradeoffs]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Augustine2018Tradeoffs_tree_rooted_1 (M : Model) (hassumptions : M.assumptions = assumptions_tree_rooted) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

/-- **Survey optimality**: the measure `memory` of the variant "Rooted trees" is tight.  $\\Theta(\\log n)$ for $k = n$. -/
-- The precondition k = n of the source is an instance predicate.
def obligation_optimal_memory_tree_rooted (M : Model) (hassumptions : M.assumptions = assumptions_tree_rooted) : Prop :=
  (∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (M.diameter w ^ 2))) alg) ∧ NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w)) (fun w => M.team w = M.size w)

-- **Survey optimality**: the measure `time` of the variant "Rooted trees" is gap.  $O(D^2)$ is matched only for trees of height about $\\sqrt{\\log n}$; for larger heights only $\\Omega(D)$ is known, a factor $D$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: For $k < n$ the lower bound $\\Omega(D^2)$ no longer applies (only $k$ nodes must be reached). Whether $O(\\min(k, D^2))$ time is achievable, and whether it is necessary, has not been addressed.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: For $k=n$ agents rooted on a tree of height $D$ much larger than $\\sqrt{\\log n}$, is $\\Omega(D^2)$ time necessary? The known bound is existential in $D$ [Disser2020General].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end tree_rooted

end dispersion

end Claims
