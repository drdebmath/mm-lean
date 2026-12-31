module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `rooted` of the family `dispersion`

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

section rooted
-- Variant "Rooted initial configuration".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, initial = rooted, timing = sync. -/
def assumptions_rooted : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("initial", "rooted"), ("timing", "sync")]

/-- **Survey result [Augustine2018Tradeoffs]** (role "introductory"), on the variant "Rooted initial configuration", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, initial = rooted, timing = sync: - agents, memory O(\\log n), time O(m).  Conditions the survey records for this result: $k = n$; knows $n$ and $m$.  DFS that leaves the smallest-identifier agent at every newly discovered node; time $O(\\min(m, k\\Delta))$ for $k \\le n$ in later restatements. -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Augustine2018Tradeoffs_rooted_0 (M : Model) (hassumptions : M.assumptions = assumptions_rooted) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => M.edges w)) alg

/-- **Survey result [Sudo2024NearLinear]** (role "other"), on the variant "Rooted initial configuration", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, initial = rooted, timing = sync: - agents, memory O(\\log(k+\\Delta)), time O(k\\log\\min(k,\\Delta)).  Also $O(k)$ time with $O(\\Delta + \\log k)$ bits, the first linear-time algorithm. Both terminate: the last settled agent detects completion and relays it through the DFS tree in $O(k)$ extra rounds. Work under any fair scheduler with atomic moves. -/
def obligation_Sudo2024NearLinear_rooted_1 (M : Model) (hassumptions : M.assumptions = assumptions_rooted) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => (M.team w * Nat.log2 ((min (M.team w) (M.degree w))))))

/-- **Survey result [Kshemkalyani2025Almost]** (role "best"), on the variant "Rooted initial configuration", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, initial = rooted, timing = sync: - agents, memory O(\\log(k+\\Delta)), time O(k).  Linear time with logarithmic memory. -/
def obligation_Kshemkalyani2025Almost_rooted_2 (M : Model) (hassumptions : M.assumptions = assumptions_rooted) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => M.team w))

/-- **Survey lower bound [Kshemkalyani2019Efficient]** on the measure `time`: at least \\Omega(k).  Bottleneck: distance.  The $\\Omega(k)$ argument is already rooted: all agents at one end of a path. -/
-- The precondition: worst case over inputs: a path with all $k$ agents on one endpoint.
-- The precondition: one edge per round.
-- The precondition: holds for randomized algorithms, unbounded memory and global communication.
def obligation_lb_Kshemkalyani2019Efficient_rooted_0 (M : Model) (hassumptions : M.assumptions = assumptions_rooted) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w)

/-- **Survey lower bound [Augustine2018Tradeoffs]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Augustine2018Tradeoffs_rooted_1 (M : Model) (hassumptions : M.assumptions = assumptions_rooted) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Rooted initial configuration" is near.  $O(\\log(k+\\Delta))$ versus $\\Omega(\\log k)$; see the base case.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Rooted initial configuration" is tight.  $O(k)$ versus $\\Omega(k)$. -/
def obligation_optimal_time_rooted (M : Model) (hassumptions : M.assumptions = assumptions_rooted) : Prop :=
  ThetaBoundTimeT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => M.team w)) (fun w => M.team w)

-- **Open question of the survey**: Is $O(k)$ time achievable with $O(\\log k)$ bits? Memory $O(\\log(k+\\Delta))$ is needed by every known algorithm to remember a port number.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end rooted

end dispersion

end Claims
