module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `base` of the family `dispersion`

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

section base
-- Variant "Arbitrary graph, arbitrary initial configuration".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync. -/
def assumptions_base : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Augustine2018Tradeoffs]** (role "introductory"), on the variant "Arbitrary graph, arbitrary initial configuration", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(\\log n), time O(mn).  Conditions the survey records for this result: $k = n$; knows $n$ and $m$.  Also $O(m)$ time with $O(n\\log n)$ bits. Introduces the problem and the memory–time trade-off view. -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Augustine2018Tradeoffs_base_0 (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (M.edges w * M.size w))) alg

/-- **Survey result [Kshemkalyani2019Efficient]** (role "other"), on the variant "Arbitrary graph, arbitrary initial configuration", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(k\\log\\Delta), time O(m).  Conditions the survey records for this result: knows $k$.  First treatment of $k \\le n$. Also $O((m-n)k)$ time with $O(\\log k + \\log\\Delta)$ bits. -/
def obligation_Kshemkalyani2019Efficient_base_1 (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.degree w)))) (Bound.bigO (fun w => M.edges w))

/-- **Survey result [Kshemkalyani2019Fast]** (role "other"), on the variant "Arbitrary graph, arbitrary initial configuration", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(\\log n), time O(\\min(m, k\\Delta)\\log k).  Conditions the survey records for this result: knows $m$, $\\Delta$, $k$.  Parallel DFS traversals merged over $O(\\log \\ell)$ passes ($\\ell$ = number of initially occupied nodes, so $\\log\\ell \\le \\log k$). Without knowing $m$: $O(k\\Delta\\log k)$ time with $O(\\log(k+\\Delta))$ bits. -/
def obligation_Kshemkalyani2019Fast_base_2 (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => ((min (M.edges w) ((M.team w * M.degree w))) * Nat.log2 (M.team w))))

/-- **Survey result [Shintaku2020Knowledge]** (role "other"), on the variant "Arbitrary graph, arbitrary initial configuration", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(\\log(k+\\Delta)), time O(\\min(m, k\\Delta, k^2)\\log \\ell).  Conditions the survey records for this result: knows a polynomial upper bound on identifiers.  Same time as [Kshemkalyani2019Fast] with no knowledge of $m$, $k$ or $\\Delta$. -/
-- Reviewed rewriting of the survey's time (`VALUE_REWRITE`): `O(\\min(m, k\\Delta, k^2)\\log \\ell)` is read as
-- `O(\\min(m, \\min(k\\Delta, k^2))\\log k)`: [Shintaku2020Knowledge]: `ℓ` is the number
-- of initially occupied nodes, at most `k`, so `log ℓ ≤ log k` and the bound in `k` is
-- implied; `min(a, b, c) = min(a, min(b, c))`.
def obligation_Shintaku2020Knowledge_base_3 (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => ((min (M.edges w) ((min ((M.team w * M.degree w)) ((M.team w ^ 2))))) * Nat.log2 (M.team w))))

/-- **Survey result [Kshemkalyani2021NearOptimal]** (role "other"), on the variant "Arbitrary graph, arbitrary initial configuration", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(\\log(k+\\Delta)), time O(\\min(m, k\\Delta)).  Removes the $\\log\\ell$ factor; matches single-source DFS. Optimal in time and memory on constant-degree graphs. Holds in the asynchronous model too. -/
def obligation_Kshemkalyani2021NearOptimal_base_4 (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => (min (M.edges w) ((M.team w * M.degree w)))))

/-- **Survey result [Sudo2024NearLinear]** (role "other"), on the variant "Arbitrary graph, arbitrary initial configuration", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(\\log(k+\\Delta)), time O(k\\log k\\,\\log\\min(k,\\Delta)).  Conditions the survey records for this result: knows a polynomial upper bound on identifiers.  First bound independent of $m$ and $\\Delta$: $O(k\\log^2 k)$. Terminating all agents simultaneously needs upper bounds on $k$ and on the number of edges among any $k$ nodes. -/
def obligation_Sudo2024NearLinear_base_5 (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => ((M.team w * Nat.log2 (M.team w)) * Nat.log2 ((min (M.team w) (M.degree w))))))

/-- **Survey result [Kshemkalyani2025Almost]** (role "best"), on the variant "Arbitrary graph, arbitrary initial configuration", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(\\log(k+\\Delta)), time O(k).  Time-optimal. Settled agents oscillate between their node and a neighbour so that the DFS head can test whether a neighbour is occupied in $O(1)$ rounds; multiple DFS traversals are merged without the $\\log$ factors. -/
def obligation_Kshemkalyani2025Almost_base_6 (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => M.team w))

/-- **Survey lower bound [Kshemkalyani2019Efficient]** on the measure `time`: at least \\Omega(k).  Bottleneck: distance.  A path with all $k$ agents at one end. Also $\\Omega(D)$, and $\\Omega(n)$ in the worst case, when $k = n$ [Augustine2018Tradeoffs]. -/
-- The precondition: worst case over inputs: a path with all $k$ agents on one endpoint.
-- The precondition: one edge per round.
-- The precondition: holds for randomized algorithms, unbounded memory and global communication.
def obligation_lb_Kshemkalyani2019Efficient_base_0 (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w)

/-- **Survey lower bound [Augustine2018Tradeoffs]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.  Two agents with identical state move in lockstep forever; stated as $\\Omega(\\log n)$ for $k = n$. Several papers quote $\\Omega(\\log(k+\\Delta))$, but the $\\log\\Delta$ term has no published proof for deterministic agents with identifiers. -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Augustine2018Tradeoffs_base_1 (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Arbitrary graph, arbitrary initial configuration" is near.  $O(\\log(k+\\Delta))$ versus $\\Omega(\\log k)$: the two differ only when $\\Delta$ is super-polynomial in $k$, and no $\\Omega(\\log\\Delta)$ lower bound is proven.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Arbitrary graph, arbitrary initial configuration" is tight.  $O(k)$ matches $\\Omega(k)$ as of 2025; the question raised in 2019–2021 of whether $\\Omega(\\min(m,k\\Delta))$ could be a lower bound is settled in the negative. -/
def obligation_optimal_time_base (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  ThetaBoundTimeT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => M.team w)) (fun w => M.team w)

-- **Open question of the survey**: Can the memory be reduced to $O(\\log k)$ bits, independent of $\\Delta$, while keeping $O(k)$ time? Equivalently, is there an $\\Omega(\\log\\Delta)$ memory lower bound for deterministic agents with identifiers? The bound $\\Omega(\\log(k+\\Delta))$ is quoted in several papers but only the $\\log k$ term is argued.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Can all agents **terminate explicitly** in $O(k)$ rounds without any knowledge of $k$, $m$ or $\\Delta$? [Sudo2024NearLinear] terminates the rooted case in $O(k)$ extra rounds but needs global upper bounds in the general case; [Kshemkalyani2025Almost] does not address termination detection for arbitrary initial configurations.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: **Ongoing dispersion** [Kshemkalyani2019Efficient]: agents that have settled must periodically leave (for example to recharge) and the configuration must be re-dispersed; no bounds beyond the original proposal are known.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end base

end dispersion

end Claims
