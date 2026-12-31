module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tree` of the family `dispersion`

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

section tree
-- Variant "Trees".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync, topology = tree. -/
def assumptions_tree : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Augustine2018Tradeoffs]** (role "introductory"), on the variant "Trees", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync, topology = tree: - agents, memory O(\\log n), time O(n).  Conditions the survey records for this result: $k = n$; knows $n$.  Memory-optimal; the authors ask whether $o(n)$ rounds are possible. -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Augustine2018Tradeoffs_tree_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => M.size w)) alg

/-- **Survey result [Kshemkalyani2025Almost]** (role "best"), on the variant "Trees", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync, topology = tree: - agents, memory O(\\log(k+\\Delta)), time O(k).  Inherited from arbitrary graphs. For $k = n$ this is $O(n)$, no better than 2018. -/
def obligation_Kshemkalyani2025Almost_tree_1 (M : Model) (hassumptions : M.assumptions = assumptions_tree) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => M.team w))

/-- **Survey lower bound [Disser2020General]** on the measure `time`: at least \\Omega(D^2).  Bottleneck: collaborative tree exploration.  Transferred from collaborative tree exploration (Theorem 2.5 of [Disser2020General]) by [Augustine2018Tradeoffs]; re-proven for the global model in [Kshemkalyani2022GlobalJ]. In addition $\\Omega(k)$ [Kshemkalyani2019Efficient]. -/
-- The precondition: $k = n$: every node must be reached.
-- The precondition: deterministic.
-- The precondition: **existential in $D$**: the hard tree has height $D=\\lceil\\sqrt{\\log n}\\rceil$, so the bound is about $\\log n$ rounds; it is not shown for larger heights.
-- The precondition: proved for collaborative exploration with labelled nodes and global communication, so it holds for dispersion [Augustine2018Tradeoffs] [Kshemkalyani2022GlobalJ].
def obligation_lb_Disser2020General_tree_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree) : Prop :=
  NeedsOmegaTimeT M (fun w => (M.diameter w ^ 2))

/-- **Survey lower bound [Augustine2018Tradeoffs]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Augustine2018Tradeoffs_tree_1 (M : Model) (hassumptions : M.assumptions = assumptions_tree) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Trees" is near.  $O(\\log(k+\\Delta))$ versus $\\Omega(\\log k)$.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Trees" is gap.  $O(n)$ for $k = n$ versus a lower bound of $\\Omega(D^2)$ that is proved only for $D\\approx\\sqrt{\\log n}$; in general the gap is polynomial.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: [Augustine2018Tradeoffs] asked for $o(n)$-round dispersion on arbitrary trees. Precisely: for $k = n$ and an arbitrary initial configuration, is there an algorithm whose time is bounded by a function of $D$ alone, ideally $O(D^2)$ as in the rooted case? No tree-specific algorithm has appeared since 2018; the linear-time general algorithms give only $O(n)$.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: With global communication, trees admit $O(D\\cdot\\max(D,k))$ rounds with $O(\\max(D, \\Delta\\log k))$ bits (arXiv version of [Kshemkalyani2020Global]); whether the $\\max(D,k)$ factor can be reduced to $D$, and whether local communication suffices, is open.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end tree

end dispersion

end Claims
