module

public import MobilityMatters.Formalization.TeamFromInstance.OmegaEach

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `non_vertex_transitive_rr` of the family `gathering-oblivious-graphs`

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

section non_vertex_transitive_rr
-- Variant "Graphs that are not vertex-transitive, round robin".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = arbitrary, multiplicity = none, network = non-vertex-transitive, order = round-robin, scheduler = sequential. -/
def assumptions_non_vertex_transitive_rr : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "arbitrary"), ("multiplicity", "none"), ("network", "non-vertex-transitive"), ("order", "round-robin"), ("scheduler", "sequential")]

/-- **Survey result [Cicerone2025NonVertexTransitive]** (role "best"), on the variant "Graphs that are not vertex-transitive, round robin", under the assumptions direction = undirected, dynamics = static, faults = none, initial = arbitrary, multiplicity = none, network = non-vertex-transitive, order = round-robin, scheduler = sequential: - agents, memory -, time O(\\ell\\,d + n).  Conditions the survey records for this result: unbounded local computation (canonical labelling of the snapshot).  Introductory and current best (Theorem 5, graphs without a terminal orbit). With a terminal orbit, a simple algorithm gathers in $O(D)$ epochs (Theorem 1): robots leave the smallest terminal orbit until one of its nodes is occupied, then all walk to that node without entering the orbit elsewhere. Graphs with a universal node, a cut node or an orbit of twins have a terminal orbit (Theorem 3); butterflies and a family of circular graphs have none (Theorem 4). The algorithms also work if the adversary changes the order in every epoch. Read in the arXiv version (v1). -/
-- `d` is `M.startDistance w`, the largest graph distance between two occupied
-- start nodes (reviewed table `START_DISTANCE_VARIANTS`): [Cicerone2025NonVertexTransitive] p.3: "∆(C) ... the maximum distance between two occupied vertices"; Lemma 1 p.4: "any resolution algorithm for Gathering on C under RR requires Ω(∆(C)) epochs"; Theorem 5 p.13: `O(occ(C) · ∆(C) + |V(G)|)` epochs.
-- The bound reads `occ`, a parameter of the obligation (reviewed table
-- `MEASURE_PARAMS`), because the generic model cannot state it: the number of occupied start nodes, `Models.occ_non_vertex_transitive_rr` ([Cicerone2025NonVertexTransitive] p.3: "occ(C) ... the number of occupied vertices"; Theorem 5 p.13: "in O(occ(C) · ∆(C) + |V(G)|) epochs"; the survey's `ℓ`).  Replacing it by the team `k ≥ occ(C)` would weaken the row (refused, ruling of 23 Nov 2026).
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the graphs without a terminal orbit, `Models.noTerminalOrbit_non_vertex_transitive_rr` ([Cicerone2025NonVertexTransitive] Definition 1 p.6: "O is terminal if ∀u ∈ V(G) \ O, ∀v ∈ O, ∃u,v-path P such that P ∩ O = {v}"; Theorem 5 p.13: "Given a non-vertex-transitive graph G with no terminal orbits and an initial configuration C = (G, λ), the Gathering problem can be solved form C under the RR scheduler in O(occ(C) · ∆(C) + |V(G)|) epochs"; the class is inhabited: `noTerminalOrbit_inhabited`, `Survey/GatheringObliviousGraphs/NvtWitness.lean` l.216, hub task 715, on the graph `G(2K₁, K₁; 3)` of §5.2 p.9; the row itself is not proved, and it is booked only bound to this class, the #706 rule).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0 (M : Model) (hassumptions : M.assumptions = assumptions_non_vertex_transitive_rr) (instances : M.World → Prop) (occ : M.World → ℕ) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => ((occ w * M.startDistance w) + M.size w)))

/-- **Survey lower bound [Cicerone2025NonVertexTransitive]** on the measure `time`: at least \\Omega(d).  Bottleneck: distance.   -/
-- The precondition: the two robots at distance $d$ must meet, and each moves at most one edge per epoch (Lemma 1).
-- The precondition: for a worst-case start, $d = D$.
-- `d` is `M.startDistance w`, the largest graph distance between two occupied
-- start nodes (reviewed table `START_DISTANCE_VARIANTS`): [Cicerone2025NonVertexTransitive] p.3: "∆(C) ... the maximum distance between two occupied vertices"; Lemma 1 p.4: "any resolution algorithm for Gathering on C under RR requires Ω(∆(C)) epochs"; Theorem 5 p.13: `O(occ(C) · ∆(C) + |V(G)|)` epochs.
-- The bound holds on **each** start (`NeedsOmegaTimeEachOn`, class every
-- start): one constant for every algorithm and every admitted start, as the
-- proof of Lemma 1 argues for each start.
def obligation_lb_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0 (M : Model) (hassumptions : M.assumptions = assumptions_non_vertex_transitive_rr) : Prop :=
  NeedsOmegaTimeEachOn M (fun w => M.startDistance w) (fun _ => True)

-- **Survey optimality**: the measure `time` of the variant "Graphs that are not vertex-transitive, round robin" is gap.  Factor $\\ell$, plus an additive $n$, without a terminal orbit; $\\Theta(D)$ in the worst case with one.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Can robots gather in $O(d)$ epochs on every graph that is not vertex-transitive and has no terminal orbit? Asked in [Cicerone2025NonVertexTransitive]. -/
-- Reviewed (hub task 267, `OPEN_STATED` of `scripts/formalize.py`): the question asks
-- whether one rule gathers, on every graph that is not vertex-transitive and has no
-- terminal orbit, from every admitted start, within `O(d)` epochs, `d = ∆(C)` the largest
-- distance between two occupied start nodes (`M.startDistance`): the time-optimal
-- algorithm against Lemma 1 asked for in [Cicerone2025NonVertexTransitive] §7 p.14 ("It
-- remains open whether it is possible to provide a time optimal resolution algorithm with
-- respect to the basic lower bound of Ω(∆(C)) provided by Lemma 1"); Theorem 5 p.13 gives
-- `O(occ(C) · ∆(C) + |V(G)|)`.  The class (`INSTANCE_CLASS`) is inhabited:
-- `noTerminalOrbit_inhabited`, `Survey/GatheringObliviousGraphs/NvtWitness.lean` l.216 (hub task 715).
-- `d` is `M.startDistance w`, the largest graph distance between two occupied
-- start nodes (reviewed table `START_DISTANCE_VARIANTS`): [Cicerone2025NonVertexTransitive] p.3: "∆(C) ... the maximum distance between two occupied vertices"; Lemma 1 p.4: "any resolution algorithm for Gathering on C under RR requires Ω(∆(C)) epochs"; Theorem 5 p.13: `O(occ(C) · ∆(C) + |V(G)|)` epochs.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the graphs without a terminal orbit, `Models.noTerminalOrbit_non_vertex_transitive_rr` ([Cicerone2025NonVertexTransitive] Definition 1 p.6: "O is terminal if ∀u ∈ V(G) \ O, ∀v ∈ O, ∃u,v-path P such that P ∩ O = {v}"; Theorem 5 p.13: "Given a non-vertex-transitive graph G with no terminal orbits and an initial configuration C = (G, λ), the Gathering problem can be solved form C under the RR scheduler in O(occ(C) · ∆(C) + |V(G)|) epochs"; the class is inhabited: `noTerminalOrbit_inhabited`, `Survey/GatheringObliviousGraphs/NvtWitness.lean` l.216, hub task 715, on the graph `G(2K₁, K₁; 3)` of §5.2 p.9; the row itself is not proved, and it is booked only bound to this class, the #706 rule).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def open_non_vertex_transitive_rr_gathering_oblivious_graphs_0 (M : Model) (hassumptions : M.assumptions = assumptions_non_vertex_transitive_rr) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.startDistance w))

end non_vertex_transitive_rr

end gathering_oblivious_graphs

end Claims
