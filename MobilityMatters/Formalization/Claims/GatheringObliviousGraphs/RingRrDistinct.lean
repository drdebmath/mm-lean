module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_rr_distinct` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GatheringObliviousGraphs.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering_oblivious_graphs
-- The survey's problem `gathering-oblivious-graphs`: Gathering by oblivious robots on graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ring_rr_distinct
-- Variant "Rings, round robin, one robot per node at the start".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = dispersed, multiplicity = none, network = ring, order = round-robin, scheduler = sequential. -/
def assumptions_ring_rr_distinct : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "dispersed"), ("multiplicity", "none"), ("network", "ring"), ("order", "round-robin"), ("scheduler", "sequential")]

/-- **Survey result [Navarra2025Oblivious]** (role "best"), on the variant "Rings, round robin, one robot per node at the start", under the assumptions direction = undirected, dynamics = static, faults = none, initial = dispersed, multiplicity = none, network = ring, order = round-robin, scheduler = sequential: - agents, memory -, time O(n).  Conditions the survey records for this result: the start is not one of the three unsolvable kinds.  Introductory and current best as far as found: at most $n-3$ epochs (Theorem V.1), with the algorithm of the setting that allows towers at the start. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the dispersed starts that are not unsolvable, `Models.solvableStart_ring_rr_distinct` ([Navarra2025Oblivious] Theorem V.1 for DISTINCT GATHERING; UC: three robots on three consecutive nodes, Theorem III.2 ii, and the full 4-node and 5-node rings, Lemmas III.2, III.3).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Navarra2025Oblivious_ring_rr_distinct_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_rr_distinct) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey lower bound [Navarra2025Oblivious]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable multiplicities.   -/
-- The precondition: three robots on three consecutive nodes, for every $n$ (Theorem III.2).
-- The precondition: the 4-node and 5-node rings with every node occupied (Lemmas III.2, III.3).
-- The precondition: the adversary chooses the cyclic order.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the unsolvable starts of DISTINCT GATHERING, `Models.unsolvableStart_ring_rr_distinct`: three robots on three consecutive nodes, for every `n` ([Navarra2025Oblivious] Theorem III.2 ii p.3: "there exists a RR scheduler that makes the GATHERING unsolvable"), or the full ring of four or of five nodes (Lemmas III.2, III.3 p.6); Definition III.3 p.3: C is unsolvable "if, for any algorithm A, there exists a sequence of activations ... that makes the GATHERING impossible"; inhabited: the 3-ring with robot `j` on node `j` (`RingRRDistinct.ring3`).
-- A proof counts only bound to that class, with a witness that it is inhabited.
-- The impossibility is **per instance** (`each`, hub task 269): every algorithm fails on every
-- admitted instance of the class, as Definition III.3 states it for each start; the team-three
-- form (no rule run by three robots gathers every dispersed start) is the 3-ring instance of it.
def obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_rr_distinct) (instances : M.World → Prop) : Prop :=
  ∀ (alg : M.Algo) (w : M.World), M.admits alg w → instances w → ¬ M.Solves alg w

/-- **Survey lower bound [Navarra2025Oblivious]** on the measure `time`: at least \\Omega(n).  Bottleneck: distance.   -/
-- The precondition: the fully occupied ring with $n \\ge 6$: whatever the gathering node, some robot is at distance $\\lfloor n/2 \\rfloor$ from it (Section V).
-- The precondition: a robot moves at most one edge per epoch.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the dispersed starts that are not unsolvable, `Models.solvableStart_ring_rr_distinct` ([Navarra2025Oblivious] Theorem V.1 for DISTINCT GATHERING; UC: three robots on three consecutive nodes, Theorem III.2 ii, and the full 4-node and 5-node rings, Lemmas III.2, III.3).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_rr_distinct) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w) instances

/-- **Survey optimality**: the measure `time` of the variant "Rings, round robin, one robot per node at the start" is tight.  $n-3$ epochs against $\\lfloor n/2 \\rfloor$. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the dispersed starts that are not unsolvable, `Models.solvableStart_ring_rr_distinct` ([Navarra2025Oblivious] Theorem V.1 for DISTINCT GATHERING; UC: three robots on three consecutive nodes, Theorem III.2 ii, and the full 4-node and 5-node rings, Lemmas III.2, III.3).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_time_ring_rr_distinct (M : Model) (hassumptions : M.assumptions = assumptions_ring_rr_distinct) (instances : M.World → Prop) : Prop :=
  ThetaBoundTimeTOn M instances Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.size w)) (fun w => M.size w)

end ring_rr_distinct

end gathering_oblivious_graphs

end Claims
