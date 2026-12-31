module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async` of the family `dispersion`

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

section async
-- Variant "Asynchronous agents".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = async. -/
def assumptions_async : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("timing", "async")]

/-- **Survey result [Kshemkalyani2019Efficient]** (role "introductory"), on the variant "Asynchronous agents", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = async: - agents, memory O(k\\log\\Delta), time O(m).  Conditions the survey records for this result: knows $k$.  Three asynchronous algorithms; the only terminating one uses $O(D\\log\\Delta)$ bits and $O(\\Delta^D)$ time. [Kshemkalyani2025AsyncTCS] is the journal treatment: $O(\\min(m,k\\Delta))$ time with $O(k\\log\\Delta)$ bits and no parameter knowledge. -/
def obligation_Kshemkalyani2019Efficient_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.degree w)))) (Bound.bigO (fun w => M.edges w))

/-- **Survey result [Kshemkalyani2021NearOptimal]** (role "other"), on the variant "Asynchronous agents", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = async: - agents, memory O(\\log(k+\\Delta)), time O(\\min(m, k\\Delta)).  Same bounds as its synchronous algorithm, in epochs. -/
def obligation_Kshemkalyani2021NearOptimal_async_1 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => (min (M.edges w) ((M.team w * M.degree w)))))

/-- **Survey result [Kshemkalyani2025Almost]** (role "other"), on the variant "Asynchronous agents", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = async: - agents, memory O(\\log(k+\\Delta)), time O(k\\log k).  First near-linear asynchronous bound, for rooted and arbitrary configurations. -/
def obligation_Kshemkalyani2025Almost_async_2 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => (M.team w * Nat.log2 (M.team w))))

/-- **Survey result [Pattanayak2025OptimalAsync]** (role "best"), on the variant "Asynchronous agents", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = async: - agents, memory O(\\log(k+\\Delta)), time O(k).  Time-optimal, rooted and arbitrary configurations. Uses the **port-one tree**: following port 1 from every node defines a structure that lets an agent check a neighbour's status in $O(1)$ epochs without timing assumptions. -/
def obligation_Pattanayak2025OptimalAsync_async_3 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => M.team w))

/-- **Survey result [Pattanayak2025OptimalAsync]** (role "best"), on the variant "Asynchronous agents", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = async: - agents, memory O(\\log(k+\\Delta)), time O(k).  Time-optimal, rooted and arbitrary configurations. Uses the **port-one tree**: following port 1 from every node defines a structure that lets an agent check a neighbour's status in $O(1)$ epochs without timing assumptions. -/
-- Companion row (hub task 512, `COMPANION_ROWS`): the original row `obligation_Pattanayak2025OptimalAsync_async_3` (every start) is kept as it is.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_async`): [Pattanayak2025OptimalAsync] Thm 2, p. 19, and Alg. 5 (rooted configuration); the arbitrary start is the sketch of §6, p. 20, which stays the original row.
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Pattanayak2025OptimalAsync_async_3_rooted (M : Model) (hassumptions : M.assumptions = assumptions_async) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => M.team w))

/-- **Survey lower bound [Kshemkalyani2019Efficient]** on the measure `time`: at least \\Omega(k).  Bottleneck: distance.  Epochs; the synchronous argument carries over. -/
-- The precondition: worst case over inputs: a path with all $k$ agents on one endpoint.
-- The precondition: one edge per round.
-- The precondition: holds for randomized algorithms, unbounded memory and global communication.
-- The precondition: counted in epochs.
def obligation_lb_Kshemkalyani2019Efficient_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w)

/-- **Survey lower bound [Augustine2018Tradeoffs]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Augustine2018Tradeoffs_async_1 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Asynchronous agents" is near.  $O(\\log(k+\\Delta))$ versus $\\Omega(\\log k)$.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Asynchronous agents" is tight.  $O(k)$ epochs versus $\\Omega(k)$. -/
def obligation_optimal_time_async (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  ThetaBoundTimeT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => M.team w)) (fun w => M.team w)

-- **Open question of the survey**: Can an asynchronous algorithm let every agent **terminate** in polynomial time without knowledge of the graph? The only terminating asynchronous algorithm known uses $O(\\Delta^{\\min(D,k)+1})$ time [Kshemkalyani2025AsyncTCS]; the linear-time algorithms keep settled agents active.
-- Not stated (hub task 197, coordinator ruling of 19 Nov 2026, R9): the survey's own question;
-- no source poses it ([Kshemkalyani2019Efficient], [Kshemkalyani2025AsyncTCS] p. 11,
-- [Kshemkalyani2021NearOptimal] p. 10, [Kshemkalyani2025Almost] pp. 5, 22,
-- [Pattanayak2025OptimalAsync] p. 20).  Its facts are [Kshemkalyani2025AsyncTCS] Table 1 (p. 2;
-- Thm 7.1, p. 9: O(Delta^{min(D,k)+1}) steps, the only terminating algorithm of that paper)
-- and p. 2 (docked robots "remain active").  The model has no terminated status (graph-agent
-- finding E2) and its goal is stabilisation (dispersed and frozen from a round on), so
-- termination cannot be stated; it was the placeholder `True`.

-- **Open question of the survey**: Semi-synchronous schedulers sit between the two models; no separation or dedicated bound is known.
-- Not stated (hub task 197, coordinator ruling of 19 Nov 2026, R10): the survey's own remark;
-- no source mentions semi-synchronous schedulers.  The model's `timing = async` is itself a
-- fair round schedule with atomic Look-Compute-Move, i.e. fair SSYNC (graph-agent finding A1,
-- hub task 197; `Timing/Async.lean`, `Common/Schedule.lean`), so a separation between SSYNC
-- and ASYNC has no second model to be stated against; it was the placeholder `True`.

end async

end dispersion

end Claims
