module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_ring` of the family `dispersion`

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

section dynamic_ring
-- Variant "Dynamic rings".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = 1-interval, faults = none, ids = unique, timing = sync, topology = ring. -/
def assumptions_dynamic_ring : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "1-interval"), ("faults", "none"), ("ids", "unique"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [Agarwalla2018DynamicRings]** (role "best"), on the variant "Dynamic rings", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = 1-interval, faults = none, ids = unique, timing = sync, topology = ring: - agents, memory O(1), time O(n).  Conditions the survey records for this result: $k = n$; full visibility; chirality.  Introductory and current best. $O(n)$ rounds under vertex permutation, under 1-interval connectivity, and under both. Without chirality: $O(n)$ for rooted configurations and for odd $n$, $O(1)$ for $n = 4$. The algorithms are essentially memoryless. Without any visibility the problem is impossible (vertex permutation, $n \\ge 3$; 1-interval connectivity, $n \\ge 2$). -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Agarwalla2018DynamicRings_dynamic_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.bigO (fun w => M.size w)) alg

/-- **Survey result [Mondal2025DkDDynamicRing]** (role "other"), on the variant "Dynamic rings", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = 1-interval, faults = none, ids = unique, timing = sync, topology = ring: - agents, memory -, time \\Theta(n).  Conditions the survey records for this result: rooted; chirality; limited visibility.  Distance-$k$-dispersion on a 1-interval connected ring with local communication; $k = 1$ is dispersion. Impossible under a semi-synchronous scheduler if the initial configuration has a multiplicity node. Memory not recorded here. -/
def obligation_Mondal2025DkDDynamicRing_dynamic_ring_1 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey result [Mondal2025SimulatingChirality]** (role "other"), on the variant "Dynamic rings", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = 1-interval, faults = none, ids = unique, timing = sync, topology = ring: - agents, memory -, time O(\\ell n).  Conditions the survey records for this result: no chirality; $\\ell$ agents, $3 \\le \\ell \\le n$.  Arbitrary initial configurations without chirality; partially answers the even-ring question of [Agarwalla2018DynamicRings]. -/
-- Reviewed rewriting of the survey's time (`VALUE_REWRITE`): `O(\\ell n)` is read as
-- `O(k n)`: [Mondal2025SimulatingChirality]: `ℓ` is the number of agents, the team `k`.
-- The source's ℓ agents, 3 ≤ ℓ ≤ n: every team of at least 3.
def obligation_Mondal2025SimulatingChirality_dynamic_ring_2 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  ClaimT M (Bound.atLeast (fun w => 3)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.team w * M.size w)))

/-- **Survey lower bound [Mondal2025DkDDynamicRing]** on the measure `time`: at least \\Omega(n).  Bottleneck: distance.  For rooted configurations on an $n$-node ring, static or 1-interval connected; a distance argument already in [Agarwalla2018DynamicRings]. -/
-- The precondition: rooted configuration on an $n$-node ring, static or 1-interval connected.
-- The precondition: $k = n$.
-- The precondition k = n of the source is the instance predicate of the bound.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_dynamic_ring`), with `k = n`: [Mondal2025DkDDynamicRing] Theorem 2, p. 7, "Any dispersion algorithm on a ring with n nodes from a rooted configuration takes Ω(n) rounds".
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w) (fun w => M.team w = M.size w ∧ instances w)

/-- **Survey optimality**: the measure `memory` of the variant "Dynamic rings" is tight.  Memoryless apart from identifiers. -/
-- The precondition k = n of the source is an instance predicate.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_memory_dynamic_ring_upper`; the lower half is NOT STATED: the survey records no lower bound on the measure `memory` that the model can state.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_memory_dynamic_ring_upper (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.bigO (fun w => M.size w)) alg

/-- **Survey optimality**: the measure `time` of the variant "Dynamic rings" is tight.  $O(n)$ versus $\\Omega(n)$ with full visibility and chirality. -/
-- The precondition k = n of the source is an instance predicate.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_dynamic_ring`), with `k = n`: [Mondal2025DkDDynamicRing] Theorem 2, p. 7, "Any dispersion algorithm on a ring with n nodes from a rooted configuration takes Ω(n) rounds" (the `Ω` conjunct only; the upper conjunct stays over every start).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_time_dynamic_ring (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) (instances : M.World → Prop) : Prop :=
  (∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.bigO (fun w => M.size w)) alg) ∧ NeedsOmegaTimeT M (fun w => M.size w) (fun w => M.team w = M.size w ∧ instances w)

-- **Open question of the survey**: Visibility strictly between none and full: how much must an agent see of a dynamic ring for dispersion to be possible? [Agarwalla2018DynamicRings]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Achiral agents on even rings of size at least 6 under vertex permutation and 1-interval connectivity: is $O(n)$ time possible from arbitrary configurations? [Agarwalla2018DynamicRings]; $O(\\ell n)$ is known without vertex permutation [Mondal2025SimulatingChirality].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end dynamic_ring

end dispersion

end Claims
