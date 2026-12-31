module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid` of the family `dispersion`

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

section grid
-- Variant "Unoriented grids".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, orientation = unoriented, timing = sync, topology = grid. -/
def assumptions_grid : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("orientation", "unoriented"), ("timing", "sync"), ("topology", "grid")]

-- **Survey result [Kshemkalyani2020Grids]** (role "best"), on the variant "Unoriented grids", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, orientation = unoriented, timing = sync, topology = grid: - agents, memory O(\\log k), time O(\\min(k, \\sqrt n)).  Conditions the survey records for this result: knows $n$ and $k$ (arXiv version).  Introductory and current best for square grids with local communication; optimal in both measures when $k = \\Omega(n)$. Placed on unoriented grids following the arXiv text, which says the agents have no consistent compass; later papers call the setting oriented (see notes). With global communication: $O(\\sqrt k)$ rounds and $O(\\log k)$ bits for every $k$, as reported by [Banerjee2024UnorientedGrids] and [Kumar2026Grid]; that result is not in the arXiv version.
-- Not stated (reviewed, hub task 209, coordinator ruling of 19 Nov 2026): square grids only
-- and oriented in [Banerjee2024UnorientedGrids] p.2's sense ([Kshemkalyani2020Grids] p.3,
-- p.19; GA-ports, since task 354 supplies the square topology); [Kshemkalyani2020Grids]
-- reads n and k (p.5; GA-known-n).
-- [Kshemkalyani2020Grids] Thm 1.2 (p.3): "Given any initial configuration of k <= n mobile
-- robots in an anonymous sqrt n x sqrt n-node grid graph G, Dispersion can be solved in
-- O(min(k, sqrt n)) time with Theta(log k) bits at each robot" (proof Thms 5.6/5.7
-- pp.24-25).
-- Task 354 restricts the topology to squares. The sources' other preconditions still apply.
-- Orientation (GA-ports): [Kshemkalyani2020Grids] Stage 1 "orders the three remaining ports
-- (except pw) in the clockwise order ... picks the second port in the order starting from pw"
-- (sect. 5.2.1 p.19), the local straight-ahead rule that [Banerjee2024UnorientedGrids] p.2 calls
-- oriented ("select the second port"); [Banerjee2024UnorientedGrids] p.1 and Table 1 p.2 and
-- [Kumar2026Grid] p.2 classify [Kshemkalyani2020Grids] as oriented, and its p.18 "robots do not
-- have access to a consistent compass" denies only a global compass.  The model is unoriented
-- (adversarial port numbers; the axis `orientation` is read by no meaning), so the row over it
-- is not implied by the source; for k < sqrt n it is close to the survey's own open question
-- `open_grid_dispersion_0`.  Knowledge (GA-known-n): "Each robot is assumed to know parameters
-- m, n, Delta, k" ([Kshemkalyani2020Grids] p.2, p.5; stage lengths in sqrt n), while
-- `knowledge := .none`.
-- Restated unchanged by planned hub task 354 (square-grid condition and orientation reading)
-- together with a known-n reading (planned hub task 141); the survey-data correction (the
-- record belongs to `grid-oriented`) is the coordinator's.

-- **Survey result [Banerjee2024UnorientedGrids]** (role "other"), on the variant "Unoriented grids", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, orientation = unoriented, timing = sync, topology = grid: - agents, memory O(\\log n), time O(\\sqrt n).  Conditions the survey records for this result: knows $n$.  The first paper to state an unoriented grid explicitly (its Theorem 6); no knowledge of $k$, and the authors note the algorithm can be adapted to unknown $n$. If [Kshemkalyani2020Grids] assumes an oriented grid, this is the best result on unoriented grids. Crash-tolerant versions are under the crash-fault branch.
-- Not stated (hub task 209): the model is a square grid following task 354, but
-- [Banerjee2024UnorientedGrids]
-- Thm 6 reads n (Alg. 2 l.2 p.9), the model gives no knowledge (GA-known-n).
-- [Banerjee2024UnorientedGrids] Thm 6 (p.12): "Consider any unoriented square grid of n nodes
-- having k robots such that k <= n where each robot has the memory O(log n) (in bits) then
-- DISPERSION can be solved deterministically in O(sqrt n) rounds."  The orientation is
-- faithful ("the ports are interconnected arbitrarily", p.2).
-- Task 354 restricts the topology to squares. The sources' other preconditions still apply.
-- Known n (GA-known-n): Algorithm 2 reads sqrt n ("while round number < 59 sqrt n", l.2;
-- "< 77 sqrt n", l.13; p.9), p.2 "when the square grid size, n, is known"; whether the
-- bounds hold without n is open (sect. 7 (iii) p.17).  The survey note's "the authors note
-- the algorithm can be adapted to unknown n" is Remark 1 (p.7), about Algorithm 1 (oriented,
-- crash faults, Thm 1), not Thm 6 (survey-data correction for the coordinator).
-- Restated unchanged by planned hub task 354 (square-grid condition) together with a known-n
-- reading (planned hub task 141).

-- **Survey result [Himani2025TriangularGrids]** (role "other"), on the variant "Unoriented grids", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, orientation = unoriented, timing = sync, topology = grid: - agents, memory O(\\log n), time O(\\sqrt n).  Conditions the survey records for this result: triangular grid.  No knowledge of $n$; the agents compute $\\sqrt n$ themselves.
-- Not stated (reviewed, hub task 209, coordinator ruling of 19 Nov 2026): [Himani2025TriangularGrids]
-- Thm 1 is on triangular grids, not on the square-lattice grids of `topology = grid`; no
-- triangular-grid topology in the engine.
-- [Himani2025TriangularGrids] Thm 1 (p.15): "Consider any unoriented triangular grid of n
-- nodes having k robots such that k <= n where each robot has memory O(log n) then Dispersion
-- can be solved deterministically in O(sqrt n) rounds"; no knowledge of n (p.1, p.3).
-- Triangular grids have internal degree 6 (p.1, p.4), while `Graphs.IsGrid` admits only a x b
-- square-lattice grids (degree at most 4).  The row over the generated model is a different
-- statement: on square grids without n it is [Banerjee2024UnorientedGrids]'s open question
-- (sect. 7 (iii) p.17), implied by no source, and on the 1 x n path it is false (GA-grid).
-- Waits on a triangular-grid topology (no task now); the survey-data correction (a
-- triangular-grid variant, or a related-result note of `grid`) is the coordinator's.

/-- **Survey lower bound [Kshemkalyani2020Grids]** on the measure `time`: at least \\Omega(\\sqrt k).  Bottleneck: distance.  Any $k$ agents on one node must spread over a region of diameter $\\Omega(\\sqrt k)$; $\\Omega(\\sqrt n)$ when $k = \\Omega(n)$. -/
-- The precondition: $k$ agents on one node: a grid ball of radius $r$ holds $O(r^2)$ nodes.
-- The precondition: any algorithm.
-- The precondition: holds on oriented and unoriented grids: the argument does not use port labels.
def obligation_lb_Kshemkalyani2020Grids_grid_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid) : Prop :=
  NeedsOmegaTimeT M (fun w => Nat.sqrt (M.team w))

/-- **Survey lower bound [Kshemkalyani2020Grids]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Kshemkalyani2020Grids_grid_1 (M : Model) (hassumptions : M.assumptions = assumptions_grid) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Unoriented grids" is tight.  $\\Theta(\\log k)$ with [Kshemkalyani2020Grids]; $O(\\log n)$ bits with [Banerjee2024UnorientedGrids].
-- Not stated (reviewed, hub task 209, coordinator ruling of 19 Nov 2026): this optimality is
-- the conjunction (`ThetaBoundT`) of the [Kshemkalyani2020Grids] upper row (withdrawn above:
-- square grids, oriented, known n and k) with the Omega(log k) memory bound
-- (`obligation_lb_Kshemkalyani2020Grids_grid_1`, stated); [Kshemkalyani2020Grids] Thm 1.2
-- (p.3) "Theta(log k) bits" and Table 2 (p.3).
-- Task 354 restricts the topology to squares. The sources' other preconditions still apply.
-- A memory-only reading (time unconstrained) would be provable today but drops
-- [Kshemkalyani2020Grids]'s time bound: a restatement, not made.  The restated form is
-- decided in planned hub task 354 (with 141).

-- **Survey optimality**: the measure `time` of the variant "Unoriented grids" is gap.  $O(\\min(k,\\sqrt n))$ [Kshemkalyani2020Grids] versus $\\Omega(\\sqrt k)$: tight for $k = \\Omega(n)$; a factor $\\sqrt k$ apart for $k \\le \\sqrt n$ and $\\sqrt{n/k}$ above, at most $n^{1/4}$. If [Kshemkalyani2020Grids] is read as oriented, the best here is $O(\\sqrt n)$ [Banerjee2024UnorientedGrids], a factor $\\sqrt{n/k}$ apart. On oriented grids the gap is closed [Kumar2026Grid].
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Can $k \\le n$ agents disperse on an **unoriented** grid in $O(\\sqrt k)$ rounds with **local** communication? On oriented grids $O(\\sqrt k)$ rounds are reached with local communication [Kumar2026Grid], and with global communication by [Kshemkalyani2020Grids] (as reported); asked in [Banerjee2025OrientedGridsFT], and for unoriented grids in [Kumar2026Grid].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: A lower bound in terms of $k$ for $k = o(\\sqrt n)$ with $O(\\log n)$ memory on unoriented grids [Banerjee2024UnorientedGrids].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Unoriented grids with no knowledge of $n$ and with faults, matching the fault-free bounds [Banerjee2024UnorientedGrids].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end grid

end dispersion

end Claims
