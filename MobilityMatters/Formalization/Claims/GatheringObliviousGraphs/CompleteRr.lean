module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `complete_rr` of the family `gathering-oblivious-graphs`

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

section complete_rr
-- Variant "Complete graphs, round robin".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = arbitrary, multiplicity = none, network = complete, order = round-robin, scheduler = sequential. -/
def assumptions_complete_rr : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "arbitrary"), ("multiplicity", "none"), ("network", "complete"), ("order", "round-robin"), ("scheduler", "sequential")]

/-- **Survey lower bound [Cicerone2025Gathering]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable multiplicities.   -/
-- The precondition: every start with at least two occupied nodes (Theorem 2).
-- The precondition: a robot can only move to an occupied or to an empty node, all alike; moving to empty nodes eventually occupies every node (unsolvable by Theorem 1), and with a hidden tower on every occupied node the adversary's order never empties a node.
-- The precondition: the same holds on complete bipartite graphs with equal sides when both sides are occupied (Theorem 2).
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the placements of one occupancy, `Models.occClass_complete_rr`: for the index `⟨n, S⟩`, the instances on `K_n` whose occupied nodes are exactly `S`, `|S| ≥ 2`, with any team and towers ([Cicerone2025Gathering] §3 p.4: "If there exists a gathering algorithm for all the placements of robots corresponding to C, we say that C is gatherable"; Theorem 2 p.6: "G is a complete graph K_n with at least two occupied vertices ... Then, C is ungatherable"; inhabited: `⟨3, {0, 1}⟩` holds `Complete.w3`).
-- A proof counts only bound to that class, with a witness that it is inhabited.
-- The class is a **family** `instances i`, one class per occupancy (`indexed`, hub task 266):
-- for each occupancy no algorithm gathers every admitted placement; a single placement can be
-- gatherable (`K_3`, two robots on two nodes), so the row is not per instance.
def obligation_lb_Cicerone2025Gathering_complete_rr_0 (M : Model) (hassumptions : M.assumptions = assumptions_complete_rr) {ι : Type} (instances : ι → M.World → Prop) : Prop :=
  ∀ i : ι, QuestionOnT M (instances i) Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Complete graphs, round robin" is impossible.  From every start with two or more occupied nodes. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the placements of one occupancy, `Models.occClass_complete_rr`: for the index `⟨n, S⟩`, the instances on `K_n` whose occupied nodes are exactly `S`, `|S| ≥ 2`, with any team and towers ([Cicerone2025Gathering] §3 p.4: "If there exists a gathering algorithm for all the placements of robots corresponding to C, we say that C is gatherable"; Theorem 2 p.6: "G is a complete graph K_n with at least two occupied vertices ... Then, C is ungatherable"; inhabited: `⟨3, {0, 1}⟩` holds `Complete.w3`).
-- A proof counts only bound to that class, with a witness that it is inhabited.
-- The class is a **family** `instances i`, one class per occupancy (`indexed`, hub task 266):
-- for each occupancy no algorithm gathers every admitted placement; a single placement can be
-- gatherable (`K_3`, two robots on two nodes), so the row is not per instance.
def obligation_optimal_time_complete_rr (M : Model) (hassumptions : M.assumptions = assumptions_complete_rr) {ι : Type} (instances : ι → M.World → Prop) : Prop :=
  ∀ i : ι, QuestionOnT M (instances i) Bound.finite Bound.finite Bound.finite Bound.finite

end complete_rr

end gathering_oblivious_graphs

end Claims
