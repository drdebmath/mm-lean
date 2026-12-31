module

public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `crash_grid` of the family `dispersion`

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

section crash_grid
-- Variant "Crash faults on unoriented grids".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = crash, ids = unique, orientation = unoriented, timing = sync, topology = grid. -/
def assumptions_crash_grid : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "crash"), ("ids", "unique"), ("orientation", "unoriented"), ("timing", "sync"), ("topology", "grid")]

/-- **Survey result [Banerjee2024UnorientedGrids]** (role "best"), on the variant "Crash faults on unoriented grids", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = crash, ids = unique, orientation = unoriented, timing = sync, topology = grid: - agents, memory O(\\sqrt n\\log n), time O(\\sqrt n\\log n).  Conditions the survey records for this result: knows $n$.  Introductory and current best (its Theorem 12, Section 6): any number of crashed agents. -/
-- Banerjee2024UnorientedGrids, Theorem 12 and Algorithm 3, pp. 13, 17.
-- This row alone gives the program the exact node count. The crash budget is f ≤ 1.
def obligation_Banerjee2024UnorientedGrids_crash_grid_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash_grid) : Prop :=
  let K := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel.withTold M M.size (known := M.size)
  ClaimT K .finite .finite (.bigO (fun w => Nat.sqrt (M.size w) * Nat.log2 (M.size w)))
    (.bigO (fun w => Nat.sqrt (M.size w) * Nat.log2 (M.size w)))

/-- **Survey lower bound [Kshemkalyani2020Grids]** on the measure `time`: at least \\Omega(\\sqrt k).  Bottleneck: distance.  $\\Omega(\\sqrt n)$ when $k = \\Omega(n)$. -/
-- The precondition: $k$ agents on one node: a grid ball of radius $r$ holds $O(r^2)$ nodes.
-- The precondition: any algorithm.
def obligation_lb_Kshemkalyani2020Grids_crash_grid_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash_grid) : Prop :=
  NeedsOmegaTimeT M (fun w => Nat.sqrt (M.team w))

/-- **Survey lower bound [Kshemkalyani2020Grids]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Kshemkalyani2020Grids_crash_grid_1 (M : Model) (hassumptions : M.assumptions = assumptions_crash_grid) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Crash faults on unoriented grids" is gap.  $O(\\sqrt n\\log n)$ versus $\\Omega(\\log k)$, a factor $\\sqrt n$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Crash faults on unoriented grids" is gap.  $O(\\sqrt n\\log n)$ versus $\\Omega(\\sqrt k)$: a $\\log n$ factor for $k = \\Omega(n)$, a factor $\\sqrt{n/k}\\,\\log n$ for smaller $k$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Unoriented grids with crashes: close the gap between $O(\\sqrt n\\log n)$ rounds with $O(\\sqrt n\\log n)$ bits and the fault-free $O(\\sqrt n)$ rounds with $O(\\log n)$ bits [Banerjee2024UnorientedGrids].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end crash_grid

end dispersion

end Claims
