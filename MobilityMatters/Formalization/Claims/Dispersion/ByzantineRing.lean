module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `byzantine_ring` of the family `dispersion`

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

section byzantine_ring
-- Variant "Weak Byzantine agents on rings".
-- Audit #201 (coordinator ruling of 19 Nov 2026): the generated model gives the agents no n
-- (GA-known-n), has no follow primitive (GA-follow) and lets faulty agents jump (GA-byz-move);
-- the [Molla2020WeakRing] row and both optimality rows are NOT STATED below until planned tasks
-- 141 (extended) and 355 and a follow reading.  The lower bounds
-- `obligation_lb_Molla2020WeakRing_byzantine_ring_0` and
-- `obligation_lb_Augustine2018Tradeoffs_byzantine_ring_1` stay stated: discharged on
-- paperRingModel FullRings (`Survey/Dispersion/Proofs.lean`), not on model_byzantine_ring;
-- non-vacuous there only once the model has a solver (#201).  The time bound is [Molla2020WeakRing]
-- §1.2 p.5 (diameter n/2, not a numbered theorem); a proof of the memory bound in this model is
-- by the identifier charge (`labelCharge` of `composeTCounted`), not by [Augustine2018Tradeoffs]
-- Thm 2's pigeonhole argument.

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = weak-byzantine, ids = unique, timing = sync, topology = ring. -/
def assumptions_byzantine_ring : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("ids", "unique"), ("timing", "sync"), ("topology", "ring")]

-- **Survey result [Molla2020WeakRing]** (role "best"), on the variant "Weak Byzantine agents on rings", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = weak-byzantine, ids = unique, timing = sync, topology = ring: - agents, memory O(\\log n), time O(n).  Conditions the survey records for this result: $k = n$; knows $n$ and $f$; $f \\le \\lfloor (n-4)/17\\rfloor$; identifiers in $[1,n]$.  Introductory and current best. Without those assumptions: $O(n^2)$ rounds with $O(\\log n)$ bits for any $f \\le n-1$ ($O(fn)$ if $f$ is known), or $n$ rounds with $O(n\\log n)$ bits. From a rooted configuration, $n-1$ rounds with $O(\\log n)$ bits for any $f \\le k-1$ without knowing $n$ or $f$.
-- Not stated (hub task 201, coordinator ruling of 19 Nov 2026): the model lacks known n
-- (GA-known-n: `knowledge := .none`, and no graph-agent knowledge value gives n), the follow
-- primitive ([Molla2020WeakRing] §3 p.10: "one robot (say A) can follow the movement of the other
-- robot B ... even if B is a Byzantine robot"; GA-follow: one Look per round) and walking
-- Byzantine agents (GA-byz-move: a faulty agent's position at t + 1 is unconstrained).
-- [Molla2020WeakRing] Thm 2 (p.11): "n node ring with n robots initially arbitrarily placed ...
-- unique ID in [1, n], O(log n) bits of memory, and knows the value of f ... When
-- f <= floor((n-4)/17), the deterministic algorithm Opt-Ring-Dispersion achieves Byzantine
-- dispersion in O(n) rounds"; each robot knows n (§1.1 p.4), and the algorithm reads n in its
-- schedule (rounds n, 2n+1, 3n+1, pp.10-11), not only to stop.  Restated after planned tasks 141
-- (extended) and 355 and a reading of the follow primitive.

/-- **Survey lower bound [Molla2020WeakRing]** on the measure `time`: at least \\Omega(n).  Bottleneck: distance.  Diameter $n/2$, $k = n$. -/
-- The precondition: $k = n$: the ring has diameter $n/2$.
-- The precondition: any algorithm.
-- The precondition k = n of the source is the instance predicate of the bound.
def obligation_lb_Molla2020WeakRing_byzantine_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_ring) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w) (fun w => M.team w = M.size w)

/-- **Survey lower bound [Augustine2018Tradeoffs]** on the measure `memory`: at least \\Omega(\\log n).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: $k = n$.
-- The precondition k = n of the source is the instance predicate of the bound.
def obligation_lb_Augustine2018Tradeoffs_byzantine_ring_1 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_ring) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.size w)) (fun w => M.team w = M.size w)

-- **Survey optimality**: the measure `memory` of the variant "Weak Byzantine agents on rings" is tight.  $\\Theta(\\log n)$.
-- Not stated (hub task 201, coordinator ruling of 19 Nov 2026): the model lacks known n
-- (GA-known-n: `knowledge := .none`, and no graph-agent knowledge value gives n), the follow
-- primitive ([Molla2020WeakRing] §3 p.10: "one robot (say A) can follow the movement of the other
-- robot B ... even if B is a Byzantine robot"; GA-follow: one Look per round) and walking
-- Byzantine agents (GA-byz-move: a faulty agent's position at t + 1 is unconstrained).
-- [Molla2020WeakRing] Thm 2 (p.11): "n node ring with n robots initially arbitrarily placed ...
-- unique ID in [1, n], O(log n) bits of memory, and knows the value of f ... When
-- f <= floor((n-4)/17), the deterministic algorithm Opt-Ring-Dispersion achieves Byzantine
-- dispersion in O(n) rounds"; each robot knows n (§1.1 p.4), and the algorithm reads n in its
-- schedule (rounds n, 2n+1, 3n+1, pp.10-11), not only to stop.  Restated after planned tasks 141
-- (extended) and 355 and a reading of the follow primitive.
-- The optimality is the conjunction of that row with the Omega(log n) lower bound
-- (`obligation_lb_Augustine2018Tradeoffs_byzantine_ring_1`, stated).  Noted for the
-- restatement (not approved now): the upper conjunct from [Molla2020WeakRing] Thm 3 p.13
-- (O(log n) bits, time finite, k = n; needs known n, not the follow primitive or f).

-- **Survey optimality**: the measure `time` of the variant "Weak Byzantine agents on rings" is tight.  $\\Theta(n)$ under the four assumptions; $O(n^2)$ without them.
-- Not stated (hub task 201, coordinator ruling of 19 Nov 2026): the model lacks known n
-- (GA-known-n: `knowledge := .none`, and no graph-agent knowledge value gives n), the follow
-- primitive ([Molla2020WeakRing] §3 p.10: "one robot (say A) can follow the movement of the other
-- robot B ... even if B is a Byzantine robot"; GA-follow: one Look per round) and walking
-- Byzantine agents (GA-byz-move: a faulty agent's position at t + 1 is unconstrained).
-- [Molla2020WeakRing] Thm 2 (p.11): "n node ring with n robots initially arbitrarily placed ...
-- unique ID in [1, n], O(log n) bits of memory, and knows the value of f ... When
-- f <= floor((n-4)/17), the deterministic algorithm Opt-Ring-Dispersion achieves Byzantine
-- dispersion in O(n) rounds"; each robot knows n (§1.1 p.4), and the algorithm reads n in its
-- schedule (rounds n, 2n+1, 3n+1, pp.10-11), not only to stop.  Restated after planned tasks 141
-- (extended) and 355 and a reading of the follow primitive.
-- The optimality is the conjunction of that row with the Omega(n) lower bound
-- (`obligation_lb_Molla2020WeakRing_byzantine_ring_0`, stated).

-- **Open question of the survey**: Keep $O(n)$ time and $O(\\log n)$ bits while dropping any of: identifiers in $[1,n]$, knowledge of $f$, the bound $f \\le (n-4)/17$, the follow primitive [Molla2020WeakRing].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Asynchronous Byzantine dispersion on rings [Molla2020WeakRing].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end byzantine_ring

end dispersion

end Claims
