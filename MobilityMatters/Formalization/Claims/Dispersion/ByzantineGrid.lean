module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `byzantine_grid` of the family `dispersion`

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

section byzantine_grid
-- Variant "Weak Byzantine agents on oriented grids".
-- Audit #200: tasks 354 and 355 implement the square-oriented topology and edge-restricted
-- Byzantine moves. The Thm 3 upper bound and time optimality use the model budget f ≤ 1.
-- The lower bounds `obligation_lb_Kshemkalyani2020Grids_byzantine_grid_0`
-- and `obligation_lb_Augustine2018Tradeoffs_byzantine_grid_1` stay stated: non-vacuous only once
-- the model has a solver (#200).  The time bound is a remark of [Kshemkalyani2020Grids] (p. 3),
-- with the argument of [Augustine2018Tradeoffs] §3.1; a proof of the memory bound in this model is
-- by the identifier charge (`labelCharge` of `composeTCounted`), not by [Augustine2018Tradeoffs]
-- Thm 2's pigeonhole argument (labels are in the view, not in the counted state).

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = weak-byzantine, ids = unique, orientation = oriented, timing = sync, topology = grid. -/
def assumptions_byzantine_grid : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("ids", "unique"), ("orientation", "oriented"), ("timing", "sync"), ("topology", "grid")]

/-- **Survey result [Banerjee2025OrientedGridsFT]** (role "best"), on the variant "Weak Byzantine agents on oriented grids", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = weak-byzantine, ids = unique, orientation = oriented, timing = sync, topology = grid: - agents, memory O(n\\log n), time O(\\sqrt n).  Conditions the survey records for this result: $k = n$; $f \\le n$.  Introductory and current best. -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Banerjee2025OrientedGridsFT_byzantine_grid_0 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_grid) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => (M.size w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => Nat.sqrt (M.size w))) alg

/-- **Survey lower bound [Kshemkalyani2020Grids]** on the measure `time`: at least \\Omega(\\sqrt n).  Bottleneck: distance.  $k = n$. -/
-- The precondition: $k = n$: the grid has diameter $2\\sqrt n$.
-- The precondition: any algorithm.
-- The precondition k = n of the source is the instance predicate of the bound.
def obligation_lb_Kshemkalyani2020Grids_byzantine_grid_0 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_grid) : Prop :=
  NeedsOmegaTimeT M (fun w => Nat.sqrt (M.size w)) (fun w => M.team w = M.size w)

/-- **Survey lower bound [Augustine2018Tradeoffs]** on the measure `memory`: at least \\Omega(\\log n).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: $k = n$.
-- The precondition k = n of the source is the instance predicate of the bound.
def obligation_lb_Augustine2018Tradeoffs_byzantine_grid_1 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_grid) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.size w)) (fun w => M.team w = M.size w)

-- **Survey optimality**: the measure `memory` of the variant "Weak Byzantine agents on oriented grids" is gap.  $O(n\\log n)$ versus $\\Omega(\\log n)$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Weak Byzantine agents on oriented grids" is tight.  $\\Theta(\\sqrt n)$. -/
def obligation_optimal_time_byzantine_grid (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_grid) : Prop :=
  obligation_Banerjee2025OrientedGridsFT_byzantine_grid_0 M hassumptions ∧
  obligation_lb_Kshemkalyani2020Grids_byzantine_grid_0 M hassumptions

-- **Open question of the survey**: Reduce the memory below $O(n\\log n)$ bits on grids with weak Byzantine agents.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Strong Byzantine agents (able to fake identifiers) on grids [Banerjee2025OrientedGridsFT].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Weak Byzantine agents on unoriented grids, and on oriented grids with $k = o(n)$ agents in $O(\\sqrt k)$ rounds; fault tolerance is named as future work in [Kumar2026Grid].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end byzantine_grid

end dispersion

end Claims
