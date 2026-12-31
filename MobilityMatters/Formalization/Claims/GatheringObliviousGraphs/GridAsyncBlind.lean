module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid_async_blind` of the family `gathering-oblivious-graphs`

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

section grid_async_blind
-- Variant "Finite grids, ASYNC, no multiplicity detection".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = dispersed, multiplicity = none, network = finite-grid, scheduler = async. -/
def assumptions_grid_async_blind : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "dispersed"), ("multiplicity", "none"), ("network", "finite-grid"), ("scheduler", "async")]

-- **Survey result [DAngelo2016Gathering]** (role "best"), on the variant "Finite grids, ASYNC, no multiplicity detection", under the assumptions direction = undirected, dynamics = static, faults = none, initial = dispersed, multiplicity = none, network = finite-grid, scheduler = async: - agents, memory -, time \\text{finite}.  Conditions the survey records for this result: the start is not one of the unsolvable ones.  Introductory and current best (Theorems 1, 3 and 5): on a grid with both sides odd every robot moves to the central node; otherwise the robots read the configuration as strings from the corners and agree on a gathering node, which stays the same while robots move toward it, and towers formed on the way do no harm. Time is not analysed.
-- Not stated (reviewed result, hub task 266, coordinator ruling of 20 Nov 2026): no model.
-- [DAngelo2016Gathering] Thms 1, 3 and 5 (pp.160-165): every start on an odd × odd grid is
-- gathered (Thm 1, p.160); on the other grids the starts that are not periodic, not symmetric
-- about an axis through edges (Thm 2, p.161) and not on the 2 × 2 grid with two or more occupied
-- nodes (Thm 4, p.163) are gathered under ASYNC without multiplicity detection (Thms 3, 5).
-- The family's engine has no finite-grid network and no async scheduler (engine finding E1:
-- generated models exist only for ring, complete and hypercube, `VARIANT_MODELS` of
-- `scripts/generate_models.py`), so the variant has no model.  The row over every admitted start
-- would also be false in a faithful model (the starts of Thms 2 and 4 are admitted): a later
-- statement needs the class of Thms 1-5 as the parameter `instances` (follow-up: an async
-- finite-grid engine).

-- **Survey lower bound [DAngelo2016Gathering]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.  
-- The precondition: starts invariant under a rotation by 90 or 180 degrees about the centre of the grid, or symmetric about an axis that passes through edges (Theorem 2); on a grid with both sides odd the centre is a node and every start is solvable (Theorem 1).
-- The precondition: every start with two or more occupied nodes on the $2 \\times 2$ grid, which behaves as a ring of four nodes (Theorem 4).
-- The precondition: the adversary activates symmetric robots together, so every move keeps the symmetry.
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Finite grids, ASYNC, no multiplicity detection" is unknown.  Finite time only; no bound on epochs is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: How many epochs does gathering on finite grids without multiplicity detection take?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end grid_async_blind

end gathering_oblivious_graphs

end Claims
