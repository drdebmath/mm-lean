module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid_oriented` of the family `dispersion`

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

section grid_oriented
-- Variant "Oriented grids".

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, orientation = oriented, timing = sync, topology = grid. -/
def assumptions_grid_oriented : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("orientation", "oriented"), ("timing", "sync"), ("topology", "grid")]

-- **Survey result [Kumar2026Grid]** (role "best"), on the variant "Oriented grids", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, orientation = oriented, timing = sync, topology = grid: - agents, memory O(\\log k), time O(\\sqrt k).  Preprint, not peer reviewed. Spread–Reverse–Collect: each group of $m$ co-located agents sweeps a square of side $2\\lceil\\sqrt m\\rceil$ from its own position and reflects it at the boundary; groups merge by label priority and at least double in size from level to level. Any initial configuration, no knowledge of $n$, $k$ or the diameter, no detection of agents crossing on an edge; the authors state it runs unchanged on the infinite oriented grid. Optimal in both measures for every $k \\le n$; matches with local communication the global-communication bound of [Kshemkalyani2020Grids].
-- Kumar2026Grid, Theorems 2 and 3, pp. 19-21, uses globally consistent compass labels (§2.1, pp. 3-4) to sweep and reflect squares. Task 354 gives this variant equal side lengths and a local straight-through port rule. The source's compass hypothesis still requires its own model or instance class.

/-- **Survey lower bound [Kshemkalyani2020Grids]** on the measure `time`: at least \\Omega(\\sqrt k).  Bottleneck: distance.  All $k$ agents on one node $v$: after $t$ rounds they occupy at most $2t^2+2t+1$ nodes, so $t \\ge \\frac12(\\sqrt{2k-1}-1)$ (restated as Theorem 1 of [Kumar2026Grid]); $\\Omega(\\sqrt n)$ when $k = \\Omega(n)$. -/
-- The precondition: $k$ agents on one node: a grid ball of radius $r$ holds at most $2r^2+2r+1$ nodes.
-- The precondition: any algorithm.
-- The precondition: holds on oriented grids, hence also on unoriented ones.
def obligation_lb_Kshemkalyani2020Grids_grid_oriented_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_oriented) : Prop :=
  NeedsOmegaTimeT M (fun w => Nat.sqrt (M.team w))

/-- **Survey lower bound [Kshemkalyani2020Grids]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Kshemkalyani2020Grids_grid_oriented_1 (M : Model) (hassumptions : M.assumptions = assumptions_grid_oriented) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Oriented grids" is tight.  $\\Theta(\\log k)$ [Kumar2026Grid].
-- Kumar2026Grid, Theorems 2 and 3, pp. 19-21, uses globally consistent compass labels (§2.1, pp. 3-4) to sweep and reflect squares. Task 354 gives this variant equal side lengths and a local straight-through port rule. The source's compass hypothesis still requires its own model or instance class.
-- This optimality is the conjunction of the [Kumar2026Grid] row (withdrawn above) with
-- the Omega(log k) memory bound (`obligation_lb_Kshemkalyani2020Grids_grid_oriented_1`,
-- stated; it holds by the identifier charge).  A memory-only restatement (time finite, the
-- rotor program) is not approved: it is weaker than the source's attribution to
-- [Kumar2026Grid]'s O(sqrt k) algorithm.  The restated form (an upper bound on square
-- oriented grids together with `NeedsOmegaT`) is decided in planned hub task 354.

-- **Survey optimality**: the measure `time` of the variant "Oriented grids" is tight.  $\\Theta(\\sqrt k)$ for every $k \\le n$ [Kumar2026Grid] (proofs not independently checked, see notes). On unoriented grids a gap remains.
-- Kumar2026Grid, Theorems 2 and 3, pp. 19-21, uses globally consistent compass labels (§2.1, pp. 3-4) to sweep and reflect squares. Task 354 gives this variant equal side lengths and a local straight-through port rule. The source's compass hypothesis still requires its own model or instance class.
-- This optimality is the conjunction of the [Kumar2026Grid] row (withdrawn above) with
-- the Omega(sqrt k) time bound (`obligation_lb_Kshemkalyani2020Grids_grid_oriented_0`,
-- proved on square witnesses; planned task 354 must check the witness's orientation).

-- **Open question of the survey**: Rectangular $W \\times H$ oriented grids with $W \\le H$: from a corner at most $W(t+1)$ nodes are reachable in $t$ rounds, so $\\lceil k/W\\rceil - 1$ rounds are needed; an algorithm matching a bound that depends on $W$ and $H$, with local communication and no knowledge of $W$ and $H$, is open [Kumar2026Grid].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: $O(\\sqrt k)$ rounds on oriented grids with asynchronous agents, or on the oriented torus [Kumar2026Grid].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Dispersion in $O(\\sqrt k)$ rounds on oriented grids with explicit termination: every agent knows when it may stop (see notes).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end grid_oriented

end dispersion

end Claims
