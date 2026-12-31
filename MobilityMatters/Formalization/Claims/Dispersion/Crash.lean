module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `crash` of the family `dispersion`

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

section crash
-- Variant "Crash faults".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = crash, ids = unique, timing = sync. -/
def assumptions_crash : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "crash"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Pattanayak2021Tolerating]** (role "introductory"), on the variant "Crash faults", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = crash, ids = unique, timing = sync: - agents, memory O(\\log(k+\\Delta)), time O(f\\cdot\\min(m, k\\Delta)).  Conditions the survey records for this result: rooted.  First crash-tolerant dispersion on arbitrary graphs: a DFS that restarts whenever the agent carrying the traversal state crashes. -/
-- The source's bounds are in the number of crashes `f`; the model fixes the budget at `f = 1`
-- (the variant's `crashes := 1`), so they are stated at that budget.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_crash`): [Pattanayak2021Tolerating] p. 3, "In this paper, we only consider rooted Cinit – all k robots are on a single node"; Thm 1.1 p. 2, "Consider any rooted initial configuration of k ≤ n mobile robots".
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Pattanayak2021Tolerating_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => (1 * (min (M.edges w) ((M.team w * M.degree w))))))

/-- **Survey result [Chand2023FaultTolerant]** (role "other"), on the variant "Crash faults", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = crash, ids = unique, timing = sync: - agents, memory O(\\log(k+\\Delta)), time O(k^2).  Conditions the survey records for this result: rooted.  Independent of $f$. For arbitrary configurations: $O((f+\\ell)\\cdot\\min(m, k\\Delta, k^2))$ rounds with $O(\\log(k+\\Delta))$ bits when $k$, $f$, $\\Delta$, $\\ell$ and $m$ are known, and $O(k^3)$ when only $k$ is known. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_crash`): [Chand2023FaultTolerant] Thm 5.6, p. 7, "Consider any rooted initial configuration"; the arbitrary start is Thm 6.5, with another bound.
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Chand2023FaultTolerant_crash_1 (M : Model) (hassumptions : M.assumptions = assumptions_crash) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => (M.team w ^ 2)))

/-- **Survey result [Pattanayak2023Spite]** (role "best"), on the variant "Crash faults", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = crash, ids = unique, timing = sync: - agents, memory O(k\\log(k+\\Delta)), time O(\\min(m, k\\Delta)).  Arbitrary configurations, no knowledge of $m$, $\\Delta$, $\\ell$, $k$ or $f$, time independent of $f$. A second algorithm trades memory for time: $O(\\min(m,k\\Delta)\\cdot(\\ell+f))$ rounds with $O(\\log(k+\\Delta))$ bits. -/
def obligation_Pattanayak2023Spite_crash_2 (M : Model) (hassumptions : M.assumptions = assumptions_crash) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 ((M.team w + M.degree w))))) (Bound.bigO (fun w => (min (M.edges w) ((M.team w * M.degree w)))))

/-- **Survey lower bound [Kshemkalyani2019Efficient]** on the measure `time`: at least \\Omega(k).  Bottleneck: distance.  Fault-free lower bound; no crash-specific lower bound is known. -/
-- The precondition: fault-free bound ($f = 0$).
-- The precondition: worst case over inputs: a path with all $k$ agents on one endpoint.
-- The precondition: one edge per round.
-- The precondition: holds for randomized algorithms, unbounded memory and global communication.
def obligation_lb_Kshemkalyani2019Efficient_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w)

/-- **Survey lower bound [Augustine2018Tradeoffs]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Augustine2018Tradeoffs_crash_1 (M : Model) (hassumptions : M.assumptions = assumptions_crash) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Crash faults" is near.  $O(\\log(k+\\Delta))$ bits are enough but only with an extra factor $(\\ell+f)$ in time; the fast algorithm uses $O(k\\log(k+\\Delta))$.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Crash faults" is gap.  $O(\\min(m,k\\Delta))$ versus $\\Omega(k)$: a factor $\\Delta$, as in the fault-free DFS era; the fault-free $O(k)$ techniques (oscillating settled agents) have not been made crash-tolerant.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is $O(k)$ time achievable with crash faults, or does fault tolerance cost a factor of $\\Delta$? No lower bound beyond the fault-free $\\Omega(k)$ is known, even with $O(\\log(k+\\Delta))$ memory [Chand2023FaultTolerant].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Simultaneously $O(\\min(m,k\\Delta))$ (or better) time and $O(\\log(k+\\Delta))$ memory for arbitrary configurations, without knowledge of $f$, $\\ell$, $\\Delta$ or $m$ [Chand2023FaultTolerant] [Pattanayak2023Spite].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Crash faults under asynchrony: no result exists.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end crash

end dispersion

end Claims
