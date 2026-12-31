module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring` of the family `dispersion`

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

section ring
-- Variant "Rings and paths".
-- Audit #212 (coordinator ruling of 19 Nov 2026).  Rings only (IsRing: cycles, n >= 3); paths are
-- covered by the variant tree.  `obligation_lb_Kshemkalyani2019Efficient_ring_0`: on rings by
-- [Augustine2018Tradeoffs] Section 3.1 p.5 (rooted ring, the farthest target about k/2 away);
-- [Kshemkalyani2019Efficient] Thm 2.1 p.5's line graph is the tree variant's witness.
-- `obligation_lb_Augustine2018Tradeoffs_ring_1` and `obligation_optimal_memory_ring`: by the
-- identifier charge (`labelCharge` of `composeTCounted`); [Augustine2018Tradeoffs] Thm 2 p.6 is
-- stated for k = n.  `open_ring_dispersion_0` concerns randomized anonymous agents with
-- termination ([Molla2019Randomness]): text only (#196 E1, #347).

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync, topology = ring. -/
def assumptions_ring : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [Augustine2018Tradeoffs]** (role "introductory"), on the variant "Rings and paths", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync, topology = ring: - agents, memory O(\\log n), time O(n).  Conditions the survey records for this result: $k = n$; knows $n$.  One algorithm for paths, rings and trees; optimal in both measures on paths and rings for $k = n$. -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Augustine2018Tradeoffs_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => M.size w)) alg

/-- **Survey result [Kshemkalyani2025Almost]** (role "best"), on the variant "Rings and paths", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync, topology = ring: - agents, memory O(\\log k), time O(k).  Inherited from arbitrary graphs; $O(\\log(k+\\Delta)) = O(\\log k)$ because $\\Delta = 2$. -/
def obligation_Kshemkalyani2025Almost_ring_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.team w))) (Bound.bigO (fun w => M.team w))

/-- **Survey lower bound [Kshemkalyani2019Efficient]** on the measure `time`: at least \\Omega(k).  Bottleneck: distance.  $\\Omega(n)$ when $k = n$, since $D = \\Theta(n)$ [Augustine2018Tradeoffs]. -/
-- The precondition: all $k$ agents on one node: the farthest target is $k/2$ away.
-- The precondition: any algorithm.
def obligation_lb_Kshemkalyani2019Efficient_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w)

/-- **Survey lower bound [Augustine2018Tradeoffs]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Augustine2018Tradeoffs_ring_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

/-- **Survey optimality**: the measure `memory` of the variant "Rings and paths" is tight.  $O(\\log k)$ versus $\\Omega(\\log k)$. -/
def obligation_optimal_memory_ring (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  ThetaBoundT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.team w))) (Bound.bigO (fun w => M.team w)) (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

/-- **Survey optimality**: the measure `time` of the variant "Rings and paths" is tight.  $O(k)$ versus $\\Omega(k)$. -/
def obligation_optimal_time_ring (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  ThetaBoundTimeT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.team w))) (Bound.bigO (fun w => M.team w)) (fun w => M.team w)

-- **Open question of the survey**: Anonymous randomized agents disperse from a **rooted** ring configuration with $O(1)$ bits in $O(n)$ rounds [Molla2019Randomness]. From an **arbitrary** configuration the known algorithm never terminates; is $O(1)$-bit dispersion with termination possible on rings?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ring

end dispersion

end Claims
