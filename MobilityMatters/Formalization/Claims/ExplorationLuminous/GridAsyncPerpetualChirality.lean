module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `grid_async_perpetual_chirality` of the family `exploration-luminous`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ExplorationLuminous.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration_luminous
-- The survey's problem `exploration-luminous`: Exploration by luminous robots
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section grid_async_perpetual_chirality
-- Variant "Grids, ASYNC, perpetual, chirality, $\\varphi = 1$ (exclusive)".

/-- The variant's assumptions, as the survey records them: chirality = common, direction = undirected, dynamics = static, faults = none, goal = perpetual, memory = lights, network = grid, scheduler = async. -/
def assumptions_grid_async_perpetual_chirality : Assumptions :=
  [("chirality", "common"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"), ("memory", "lights"), ("network", "grid"), ("scheduler", "async")]

/-- **Survey lower bound [Bramas2026AsyncGrid]** on the measure `agents`: at least \\text{impossible}.  Bottleneck: locality.   -/
-- The precondition: any number of robots and colours, even with common chirality (Theorem 2).
-- The precondition: robots may never share a node (the model of the paper).
-- The precondition: the adversary prevents any group of robots from crossing a fence of width two (test of the fence).
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- Reviewed (hub tasks #154 P1 and #764 2b, 9 Dec 2026): [Bramas2026AsyncGrid]
-- Theorem 2, node-exclusive perpetual exploration at visibility one with common
-- chirality (`ExclusivePerpetual.meaning` in `model_grid_async_perpetual_chirality`).
-- The journal counter-execution (TCS 1082 (2026) 116072, §3.1 p. 7) uses
-- round-robin singleton activations, a fair SSYNC execution, so the impossibility
-- holds under the present scheduler for any finite team and palette.  STATED ONLY.
def obligation_lb_Bramas2026AsyncGrid_grid_async_perpetual_chirality_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_chirality) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Grids, ASYNC, perpetual, chirality, $\\varphi = 1$ (exclusive)" is impossible.  For exclusive robots. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
-- Reviewed (hub tasks #154 P1 and #764 2b, 9 Dec 2026): [Bramas2026AsyncGrid]
-- Theorem 2, node-exclusive perpetual exploration at visibility one with common
-- chirality (`ExclusivePerpetual.meaning` in `model_grid_async_perpetual_chirality`).
-- The journal counter-execution (TCS 1082 (2026) 116072, §3.1 p. 7) uses
-- round-robin singleton activations, a fair SSYNC execution, so the impossibility
-- holds under the present scheduler for any finite team and palette.  STATED ONLY.
def obligation_optimal_agents_grid_async_perpetual_chirality (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_chirality) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Grids, ASYNC, perpetual, chirality, $\\varphi = 1$ (exclusive)" is impossible.  For exclusive robots. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
-- Reviewed (hub tasks #154 P1 and #764 2b, 9 Dec 2026): [Bramas2026AsyncGrid]
-- Theorem 2, node-exclusive perpetual exploration at visibility one with common
-- chirality (`ExclusivePerpetual.meaning` in `model_grid_async_perpetual_chirality`).
-- The journal counter-execution (TCS 1082 (2026) 116072, §3.1 p. 7) uses
-- round-robin singleton activations, a fair SSYNC execution, so the impossibility
-- holds under the present scheduler for any finite team and palette.  STATED ONLY.
def obligation_optimal_colours_grid_async_perpetual_chirality (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_chirality) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

-- **Open question of the survey**: Is perpetual grid exploration with $\\varphi = 1$ solvable under ASYNC when robots may share nodes (form towers)? Terminating exploration is, with three robots and three colours [Nagahama2022Grid].
-- Not stated (hub task #764 2b, 9 Dec 2026; per hub task #240 ruling and #154 P1): the
-- variant's model `model_grid_async_perpetual_chirality` now enforces node exclusion as
-- a conjunct of the goal (`ExclusivePerpetual.meaning`), matching [Bramas2026AsyncGrid]
-- Theorem 2 (R1-R3).  This open question asks about robots that may share nodes (form
-- towers), which is a different model and cannot be stated on the node-exclusive model.

end grid_async_perpetual_chirality

end exploration_luminous

end Claims
