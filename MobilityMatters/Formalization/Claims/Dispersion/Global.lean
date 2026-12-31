module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `global` of the family `dispersion`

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

section global
-- Variant "Global communication".

/-- The variant's assumptions, as the survey records them: communication = global, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync. -/
def assumptions_global : Assumptions :=
  [("communication", "global"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Kshemkalyani2022GlobalJ]** (role "introductory"), on the variant "Global communication", under the assumptions communication = global, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(\\log(k+\\Delta)), time O(k\\Delta).  Or $O(\\min(m,k\\Delta))$ time with $O(\\Delta+\\log k)$ bits. A BFS-based algorithm gives $O((D+k)\\Delta(D+\\Delta))$ time with $O(\\log D + \\Delta\\log k)$ bits. The conference version [Kshemkalyani2020Global] claimed $O(\\min(m,k\\Delta))$ time with $O(\\log(k+\\Delta))$ bits; the journal version withdraws that combination. -/
def obligation_Kshemkalyani2022GlobalJ_global_0 (M : Model) (hassumptions : M.assumptions = assumptions_global) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => (M.team w * M.degree w)))

/-- **Survey result [Kshemkalyani2025Almost]** (role "best"), on the variant "Global communication", under the assumptions communication = global, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(\\log(k+\\Delta)), time O(k).  Inherited from the local-communication model, which is weaker; no algorithm specific to global communication does better. -/
def obligation_Kshemkalyani2025Almost_global_1 (M : Model) (hassumptions : M.assumptions = assumptions_global) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => M.team w))

/-- **Survey lower bound [Kshemkalyani2022GlobalJ]** on the measure `time`: at least \\Omega(k).  Bottleneck: distance.  Re-proven for the global model; $\\Omega(D^2)$ on trees when $k = n$. -/
-- The precondition: worst case over inputs: a path with all $k$ agents on one endpoint.
-- The precondition: one edge per round.
-- The precondition: re-proven for global communication.
def obligation_lb_Kshemkalyani2022GlobalJ_global_0 (M : Model) (hassumptions : M.assumptions = assumptions_global) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w)

/-- **Survey lower bound [Kshemkalyani2022GlobalJ]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
-- The precondition: identifiers in $[1,k]$ counted as memory.
def obligation_lb_Kshemkalyani2022GlobalJ_global_1 (M : Model) (hassumptions : M.assumptions = assumptions_global) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Global communication" is near.  $O(\\log(k+\\Delta))$ versus $\\Omega(\\log k)$.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Global communication" is tight.  Inherited $O(k)$ versus $\\Omega(k)$. -/
def obligation_optimal_time_global (M : Model) (hassumptions : M.assumptions = assumptions_global) : Prop :=
  ThetaBoundTimeT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => M.team w)) (fun w => M.team w)

-- **Open question of the survey**: Does global communication buy anything for dispersion? Since $O(k)$ time with $O(\\log(k+\\Delta))$ bits holds with local communication, a separation could only come from memory ($O(\\log k)$ bits), from termination detection, or from the BFS-style question of achieving time close to $O(D)$-dependent bounds for small $D$.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: [Kshemkalyani2022GlobalJ] asks for $O(\\min(m,k\\Delta))$ time with only $O(\\log(k+\\Delta))$ bits in the global model; this is implied by the later local-model result, so the live version of the question is the memory question above.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end global

end dispersion

end Claims
