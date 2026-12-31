module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_rr` of the family `gathering-oblivious-graphs`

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

section ring_rr
-- Variant "Rings, round robin, no multiplicity detection".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = arbitrary, multiplicity = none, network = ring, order = round-robin, scheduler = sequential. -/
def assumptions_ring_rr : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "arbitrary"), ("multiplicity", "none"), ("network", "ring"), ("order", "round-robin"), ("scheduler", "sequential")]

/-- **Survey result [Navarra2025Oblivious]** (role "best"), on the variant "Rings, round robin, no multiplicity detection", under the assumptions direction = undirected, dynamics = static, faults = none, initial = arbitrary, multiplicity = none, network = ring, order = round-robin, scheduler = sequential: - agents, memory -, time O(n).  Conditions the survey records for this result: the start is not one of the unsolvable starts.  Introductory and current best: at most $n-3$ epochs (Theorem V.1); no earlier round-robin result on rings was found. Read in the arXiv version (v2). -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the starts that are not unsolvable, `Models.solvableStart_ring_rr` ([Navarra2025Oblivious] Theorem V.1: "for each configuration C not belonging to the corresponding set UC"; UC: occupied nodes exactly two adjacent nodes with `k ≥ 3`, exactly three consecutive nodes, every node with `k > n` or on the 4- and 5-node rings (Theorem III.2 iii, Lemmas III.2, III.3 p.6; the full ring of `n ≥ 6` nodes with one robot per node is solvable, hub task 268), and on the 5-node ring four occupied nodes with `k ≥ 5` or three with a tower next to another occupied node with `k ≥ 4` -- Theorems III.2, III.3, Corollary III.1; `k ≥ 4` in the last case is a repaired source claim: Theorem III.3 says `k ≥ 5`, and the start `0, 0, 1, 3` of four robots is gathered by no rule, `RingRRFive.no_rule_gathers_five_four`).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Navarra2025Oblivious_ring_rr_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_rr) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey lower bound [Navarra2025Oblivious]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable multiplicities.   -/
-- The precondition: $k \\ge 3$ robots whose occupied nodes are exactly two adjacent nodes, three consecutive nodes, or all $n$ nodes (Theorem III.2).
-- The precondition: on the 5-node ring with $k \\ge 5$ robots: three occupied nodes with a tower next to another occupied node (Theorem III.3), or four occupied nodes (Corollary III.1).
-- The precondition: the adversary chooses where the hidden towers are and the cyclic order; on two adjacent occupied nodes every robot must move to the other node (Lemma III.1), and an order that alternates between the two nodes never empties either.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the unsolvable starts, `Models.unsolvableStart_ring_rr`: occupied nodes exactly two adjacent nodes with `k ≥ 3`, exactly three consecutive nodes, every node with `k > n` or on the 4- and 5-node rings, or the exceptions of the 5-node ring ([Navarra2025Oblivious] Definition III.3 p.3: "C is Unsolvable if, for any algorithm A, there exists a sequence of activations ..."; Theorem III.2 p.3, Theorem III.3 and Corollary III.1 p.5, Lemmas III.2, III.3 p.6; `k ≥ 4` in the 5-node tower case is the repaired source claim `RingRRFive.no_rule_gathers_five_four`; inhabited: `RingRR.start4`, robots on two adjacent nodes of the 4-ring).
-- A proof counts only bound to that class, with a witness that it is inhabited.
-- The impossibility is **per instance** (`each`, hub task 268): every algorithm fails on every
-- admitted instance of the class, as the source states it for each start (Definition III.3).
def obligation_lb_Navarra2025Oblivious_ring_rr_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_rr) (instances : M.World → Prop) : Prop :=
  ∀ (alg : M.Algo) (w : M.World), M.admits alg w → instances w → ¬ M.Solves alg w

/-- **Survey lower bound [Navarra2025Oblivious]** on the measure `time`: at least \\Omega(n).  Bottleneck: distance.   -/
-- The precondition: a solvable start with $n-1$ occupied nodes, $n \\ge 6$: every node is at distance at least $\\lfloor n/2 \\rfloor - 1$ from some robot.
-- The precondition: under round robin a robot moves at most one edge per epoch.
-- The precondition: the paper argues with the fully occupied ring (Section V), which can be gathered only when it starts with one robot per node.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the starts that are not unsolvable, `Models.solvableStart_ring_rr` ([Navarra2025Oblivious] Theorem V.1: "for each configuration C not belonging to the corresponding set UC"; UC: occupied nodes exactly two adjacent nodes with `k ≥ 3`, exactly three consecutive nodes, every node with `k > n` or on the 4- and 5-node rings (Theorem III.2 iii, Lemmas III.2, III.3 p.6; the full ring of `n ≥ 6` nodes with one robot per node is solvable, hub task 268), and on the 5-node ring four occupied nodes with `k ≥ 5` or three with a tower next to another occupied node with `k ≥ 4` -- Theorems III.2, III.3, Corollary III.1; `k ≥ 4` in the last case is a repaired source claim: Theorem III.3 says `k ≥ 5`, and the start `0, 0, 1, 3` of four robots is gathered by no rule, `RingRRFive.no_rule_gathers_five_four`).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Navarra2025Oblivious_ring_rr_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_rr) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w) instances

/-- **Survey optimality**: the measure `time` of the variant "Rings, round robin, no multiplicity detection" is tight.  $n-3$ epochs against about $n/2$. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the starts that are not unsolvable, `Models.solvableStart_ring_rr` ([Navarra2025Oblivious] Theorem V.1: "for each configuration C not belonging to the corresponding set UC"; UC: occupied nodes exactly two adjacent nodes with `k ≥ 3`, exactly three consecutive nodes, every node with `k > n` or on the 4- and 5-node rings (Theorem III.2 iii, Lemmas III.2, III.3 p.6; the full ring of `n ≥ 6` nodes with one robot per node is solvable, hub task 268), and on the 5-node ring four occupied nodes with `k ≥ 5` or three with a tower next to another occupied node with `k ≥ 4` -- Theorems III.2, III.3, Corollary III.1; `k ≥ 4` in the last case is a repaired source claim: Theorem III.3 says `k ≥ 5`, and the start `0, 0, 1, 3` of four robots is gathered by no rule, `RingRRFive.no_rule_gathers_five_four`).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_time_ring_rr (M : Model) (hassumptions : M.assumptions = assumptions_ring_rr) (instances : M.World → Prop) : Prop :=
  ThetaBoundTimeTOn M instances Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.size w)) (fun w => M.size w)

-- **Open question of the survey**: Which sequential schedulers between round robin and an arbitrary sequential scheduler still allow gathering on rings without multiplicity detection? [Navarra2025Oblivious] ask about other sequential schedulers; on graphs that are not vertex-transitive, a new order in every epoch suffices [Cicerone2025NonVertexTransitive].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ring_rr

end gathering_oblivious_graphs

end Claims
