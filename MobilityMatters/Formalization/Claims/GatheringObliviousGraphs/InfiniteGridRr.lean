module

public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.TeamFromInstance.OmegaEach

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `infinite_grid_rr` of the family `gathering-oblivious-graphs`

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

section infinite_grid_rr
-- Variant "Infinite grid, round robin".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = arbitrary, multiplicity = none, network = infinite-grid, order = round-robin, scheduler = sequential. -/
def assumptions_infinite_grid_rr : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "arbitrary"), ("multiplicity", "none"), ("network", "infinite-grid"), ("order", "round-robin"), ("scheduler", "sequential")]

/-- **Survey result [Cicerone2025Gathering]** (role "best"), on the variant "Infinite grid, round robin", under the assumptions direction = undirected, dynamics = static, faults = none, initial = arbitrary, multiplicity = none, network = infinite-grid, order = round-robin, scheduler = sequential: - agents, memory -, time O(d).  Conditions the survey records for this result: the start is neither two adjacent occupied nodes nor three occupied nodes of a $2 \\times 2$ square.  Introductory and current best (Theorem 5): shrink the smallest rectangle enclosing the robots, keeping a corner empty, down to two opposite nodes of a $2 \\times 2$ square, then gather on one of its two empty nodes within one epoch. Stated as $O(n+m)$ epochs for the $m \\times n$ enclosing rectangle (their $m$, $n$ count rows and columns), which is $O(d)$. Preprint. Read in the arXiv version (v1). -/
-- `d` is `M.startDistance w`, the largest graph distance between two occupied
-- start nodes (reviewed table `START_DISTANCE_VARIANTS`): [Cicerone2025Gathering] Lemma 1 p.4, proof: "r and r′ have to meet ... This requires ∆(C)/2 moves for each robot and hence, due to the RR scheduler, ∆(C)/2 epochs"; Theorem 5 p.21 and p.23: `O(n + m)` epochs for the `m × n` rectangle enclosing the robots, and `m + n ≤ 2∆(C) + 2` (L¹ distance), so `O(∆(C))`.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the starts not in `U_ST`, `ObliviousGraphGathering.notUST` ([Cicerone2025Gathering] §6.2 p.20: `U_ST` is the `(1×2)`-configuration and the `(2×2)`-configuration with three occupied nodes; Theorem 5 p.21: "If C ∉ U_ST, then the Gathering problem can be optimally solved in C under the RR scheduler"; p.23: `O(n + m)` epochs, and `m + n ≤ 2∆(C) + 2`, so `O(d)`; inhabited: `ObliviousGraphGathering.rowInstance`, `grid_admitted_exists`).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Cicerone2025Gathering_infinite_grid_rr_0 (M : Model) (hassumptions : M.assumptions = assumptions_infinite_grid_rr) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.startDistance w))

/-- **Survey lower bound [Cicerone2025Gathering]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable multiplicities.   -/
-- The precondition: two adjacent occupied nodes (Theorem 1).
-- The precondition: one of the two kinds of three-node paths must also be excluded (Corollary 1): the algorithm of Theorem 5 excludes three occupied nodes of a $2 \\times 2$ square; a variant that is only sketched excludes three consecutive nodes of a row instead (Theorem 6).
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: `Models.occClass_infinite_grid_rr`: for the index `some S`, the placements of one occupancy `S` of two adjacent nodes (a `P₂`; [Cicerone2025Gathering] Theorem 1 p.6); for the index `none`, every placement whose occupied nodes form a three-node path, of both kinds (the corner of a unit square and three nodes of a row or column; Corollary 1 p.8, second bullet: "if |P3^v| > 1, C is ungatherable by any algorithm A if the occupied vertices in C form a path in P3^A_v", and p.20); any team and towers; inhabited: `some {(0,0),(1,0)}` and `none` with the start `(0,0),(1,0),(2,0)`.
-- A proof counts only bound to that class, with a witness that it is inhabited.
-- The class is a **family** `instances i` (`indexed`, hub task 267).  For `some S` no algorithm
-- gathers every placement of the one occupancy `S` (a single placement can be gatherable).  The
-- class `none` says that **no single rule gathers every placement of both kinds of three-node
-- paths**; it does not say that one such occupancy is ungatherable (`A_ST` of Theorem 5 gathers
-- every placement of three nodes of a row).  Theorem 6 p.23 (the other choice of excluded path)
-- is only sketched and is not stated.
def obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0 (M : Model) (hassumptions : M.assumptions = assumptions_infinite_grid_rr) {ι : Type} (instances : ι → M.World → Prop) : Prop :=
  ∀ i : ι, QuestionOnT M (instances i) Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Cicerone2025Gathering]** on the measure `time`: at least \\Omega(d).  Bottleneck: distance.   -/
-- The precondition: the two robots at distance $d$ must meet, and each moves at most one edge per epoch (proof of Lemma 1).
-- `d` is `M.startDistance w`, the largest graph distance between two occupied
-- start nodes (reviewed table `START_DISTANCE_VARIANTS`): [Cicerone2025Gathering] Lemma 1 p.4, proof: "r and r′ have to meet ... This requires ∆(C)/2 moves for each robot and hence, due to the RR scheduler, ∆(C)/2 epochs"; Theorem 5 p.21 and p.23: `O(n + m)` epochs for the `m × n` rectangle enclosing the robots, and `m + n ≤ 2∆(C) + 2` (L¹ distance), so `O(∆(C))`.
-- The bound holds on **each** start (`NeedsOmegaTimeEachOn`, class every
-- start): one constant for every algorithm and every admitted start, as the
-- proof of Lemma 1 argues for each start.
def obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1 (M : Model) (hassumptions : M.assumptions = assumptions_infinite_grid_rr) : Prop :=
  NeedsOmegaTimeEachOn M (fun w => M.startDistance w) (fun _ => True)

/-- **Survey optimality**: the measure `time` of the variant "Infinite grid, round robin" is tight.  $\\Theta(d)$ epochs. -/
-- `d` is `M.startDistance w`, the largest graph distance between two occupied
-- start nodes (reviewed table `START_DISTANCE_VARIANTS`): [Cicerone2025Gathering] Lemma 1 p.4, proof: "r and r′ have to meet ... This requires ∆(C)/2 moves for each robot and hence, due to the RR scheduler, ∆(C)/2 epochs"; Theorem 5 p.21 and p.23: `O(n + m)` epochs for the `m × n` rectangle enclosing the robots, and `m + n ≤ 2∆(C) + 2` (L¹ distance), so `O(∆(C))`.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the starts not in `U_ST`, `ObliviousGraphGathering.notUST` ([Cicerone2025Gathering] §6.2 p.20: `U_ST` is the `(1×2)`-configuration and the `(2×2)`-configuration with three occupied nodes; Theorem 5 p.21: "If C ∉ U_ST, then the Gathering problem can be optimally solved in C under the RR scheduler"; p.23: `O(n + m)` epochs, and `m + n ≤ 2∆(C) + 2`, so `O(d)`; inhabited: `ObliviousGraphGathering.rowInstance`, `grid_admitted_exists`).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_time_infinite_grid_rr (M : Model) (hassumptions : M.assumptions = assumptions_infinite_grid_rr) (instances : M.World → Prop) : Prop :=
  ThetaBoundTimeTOn M instances Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.startDistance w)) (fun w => M.startDistance w)

end infinite_grid_rr

end gathering_oblivious_graphs

end Claims
