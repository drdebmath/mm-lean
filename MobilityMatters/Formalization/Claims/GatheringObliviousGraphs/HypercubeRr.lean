module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `hypercube_rr` of the family `gathering-oblivious-graphs`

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

section hypercube_rr
-- Variant "Hypercubes, round robin".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = arbitrary, multiplicity = none, network = hypercube, order = round-robin, scheduler = sequential. -/
def assumptions_hypercube_rr : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "arbitrary"), ("multiplicity", "none"), ("network", "hypercube"), ("order", "round-robin"), ("scheduler", "sequential")]

/-- **Survey result [Cicerone2025Gathering]** (role "best"), on the variant "Hypercubes, round robin", under the assumptions direction = undirected, dynamics = static, faults = none, initial = arbitrary, multiplicity = none, network = hypercube, order = round-robin, scheduler = sequential: - agents, memory -, time O(\\log n).  Conditions the survey records for this result: dimension at least 3; the start is not one of the unsolvable ones.  Introductory and current best (Theorem 4): the algorithm shrinks the smallest subcube containing all robots by one dimension at a time, in $O(1)$ epochs per dimension. Preprint. Read in the arXiv version (v1). -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the starts on `Q_d`, `d ≥ 3`, that are not unsolvable, `Models.solvableStart_hypercube_rr` ([Cicerone2025Gathering] Theorem 4: "the Gathering problem can be optimally solved in C under the RR scheduler if and only if C ∉ U_H", algorithm A_H for `b ≥ 3`; U_H: the occupied nodes induce a P2 or a P3, or every node is occupied -- Theorem 1 and Corollary 1).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Cicerone2025Gathering_hypercube_rr_0 (M : Model) (hassumptions : M.assumptions = assumptions_hypercube_rr) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w)))

/-- **Survey lower bound [Cicerone2025Gathering]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable multiplicities.   -/
-- The precondition: starts whose occupied nodes are two adjacent nodes or all $n$ nodes (Theorem 1, for every vertex- and edge-transitive graph).
-- The precondition: starts whose occupied nodes form a path of three nodes (Corollary 1): every algorithm must reach an empty node with all robots on its neighbours (Theorem 3) and then a path of three occupied nodes, and in a hypercube all such paths look alike.
-- The precondition: the adversary chooses the hidden towers and the order.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the placements of one unsolvable occupancy, `Models.occClass_hypercube_rr`: for the index `⟨d, S⟩`, the instances on `Q_d` whose occupied nodes are exactly `S`, with `S` in `U_H` (the occupied nodes induce a `P₂` or a `P₃`, or every node is occupied), any team and towers ([Cicerone2025Gathering] §3 p.4: "If there exists a gathering algorithm for all the placements of robots corresponding to C, we say that C is gatherable"; Theorem 1 p.6: two neighbouring occupied vertices, or every vertex occupied, on a vertex-edge-transitive graph, `Q_d` is one, p.8; Corollary 1 p.8 and p.9: "when the graph is a hypercube, all P3 are equivalent"; inhabited: `⟨3, {000, 100}⟩` with two robots on the two words).
-- A proof counts only bound to that class, with a witness that it is inhabited.
-- The class is a **family** `instances i`, one class per occupancy (`indexed`, hub task 267):
-- for each unsolvable occupancy no algorithm gathers every admitted placement; a single
-- placement can be gatherable (two robots on two adjacent words), so the row is not per instance.
def obligation_lb_Cicerone2025Gathering_hypercube_rr_0 (M : Model) (hassumptions : M.assumptions = assumptions_hypercube_rr) {ι : Type} (instances : ι → M.World → Prop) : Prop :=
  ∀ i : ι, QuestionOnT M (instances i) Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Cicerone2025Gathering]** on the measure `time`: at least \\Omega(\\log n).  Bottleneck: distance.   -/
-- The precondition: two robots at distance $D = \\log n$ must meet, and each moves at most one edge per epoch (Lemma 1).
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the starts on `Q_d`, `d ≥ 3`, that are not unsolvable, `Models.solvableStart_hypercube_rr` ([Cicerone2025Gathering] Theorem 4: "the Gathering problem can be optimally solved in C under the RR scheduler if and only if C ∉ U_H", algorithm A_H for `b ≥ 3`; U_H: the occupied nodes induce a P2 or a P3, or every node is occupied -- Theorem 1 and Corollary 1).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Cicerone2025Gathering_hypercube_rr_1 (M : Model) (hassumptions : M.assumptions = assumptions_hypercube_rr) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M (fun w => Nat.log2 (M.size w)) instances

/-- **Survey optimality**: the measure `time` of the variant "Hypercubes, round robin" is tight.  $\\Theta(\\log n)$ epochs. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the starts on `Q_d`, `d ≥ 3`, that are not unsolvable, `Models.solvableStart_hypercube_rr` ([Cicerone2025Gathering] Theorem 4: "the Gathering problem can be optimally solved in C under the RR scheduler if and only if C ∉ U_H", algorithm A_H for `b ≥ 3`; U_H: the occupied nodes induce a P2 or a P3, or every node is occupied -- Theorem 1 and Corollary 1).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_time_hypercube_rr (M : Model) (hassumptions : M.assumptions = assumptions_hypercube_rr) (instances : M.World → Prop) : Prop :=
  ThetaBoundTimeTOn M instances Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (fun w => Nat.log2 (M.size w))

end hypercube_rr

end gathering_oblivious_graphs

end Claims
