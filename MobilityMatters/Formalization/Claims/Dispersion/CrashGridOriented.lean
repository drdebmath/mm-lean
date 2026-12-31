module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `crash_grid_oriented` of the family `dispersion`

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

section crash_grid_oriented
-- Variant "Crash faults on oriented grids".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = crash, ids = unique, orientation = oriented, timing = sync, topology = grid. -/
def assumptions_crash_grid_oriented : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "crash"), ("ids", "unique"), ("orientation", "oriented"), ("timing", "sync"), ("topology", "grid")]

/-- **Survey result [Banerjee2024UnorientedGrids]** (role "introductory"), on the variant "Crash faults on oriented grids", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = crash, ids = unique, orientation = oriented, timing = sync, topology = grid: - agents, memory O(\\log n), time O(\\sqrt n).  Conditions the survey records for this result: knows $n$.  Its Theorem 1 (Section 4): $f \\le k \\le n$ crashed agents; the authors remark that the algorithm can be modified to work without knowing $n$. The same paper treats unoriented grids with crashes (that setting). -/
def obligation_Banerjee2024UnorientedGrids_crash_grid_oriented_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash_grid_oriented) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => Nat.sqrt (M.size w)))

/-- **Survey result [Banerjee2025OrientedGridsFT]** (role "best"), on the variant "Crash faults on oriented grids", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = crash, ids = unique, orientation = oriented, timing = sync, topology = grid: - agents, memory O(\\log n), time O(\\sqrt n).  Any $f \\le n$, no knowledge of $n$; stated for $k = n$ and, by its Remark 2, for every $k \\le n$; optimal in both measures for $k = \\Omega(n)$. -/
def obligation_Banerjee2025OrientedGridsFT_crash_grid_oriented_1 (M : Model) (hassumptions : M.assumptions = assumptions_crash_grid_oriented) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => Nat.sqrt (M.size w)))

/-- **Survey lower bound [Kshemkalyani2020Grids]** on the measure `time`: at least \\Omega(\\sqrt k).  Bottleneck: distance.  $\\Omega(\\sqrt n)$ when $k = \\Omega(n)$. -/
-- The precondition: $k$ agents on one node: a grid ball of radius $r$ holds $O(r^2)$ nodes.
-- The precondition: any algorithm.
def obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash_grid_oriented) : Prop :=
  NeedsOmegaTimeT M (fun w => Nat.sqrt (M.team w))

/-- **Survey lower bound [Kshemkalyani2020Grids]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_1 (M : Model) (hassumptions : M.assumptions = assumptions_crash_grid_oriented) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

/-- **Survey optimality**: the measure `memory` of the variant "Crash faults on oriented grids" is tight.  $O(\\log n)$ versus $\\Omega(\\log k)$: $\\Theta(\\log n)$ when $k = n^{\\Omega(1)}$. -/
def obligation_optimal_memory_crash_grid_oriented (M : Model) (hassumptions : M.assumptions = assumptions_crash_grid_oriented) : Prop :=
  obligation_Banerjee2025OrientedGridsFT_crash_grid_oriented_1 M hassumptions ∧
  obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_1 M hassumptions

-- **Survey optimality**: the measure `time` of the variant "Crash faults on oriented grids" is gap.  $\\Theta(\\sqrt n)$ for $k = \\Omega(n)$; for $k = o(n)$, $O(\\sqrt n)$ versus $\\Omega(\\sqrt k)$, a factor $\\sqrt{n/k}$. Without faults $O(\\sqrt k)$ is known on oriented grids [Kumar2026Grid].
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Crash-tolerant dispersion in $O(\\sqrt k)$ rounds on oriented grids for $k = o(n)$; the fault-free case is solved by [Kumar2026Grid], which names fault tolerance as future work.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end crash_grid_oriented

end dispersion

end Claims
