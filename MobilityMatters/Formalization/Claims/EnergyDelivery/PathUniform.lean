module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `path_uniform` of the family `energy-delivery`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/EnergyDelivery.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace energy_delivery
-- The survey's problem `energy-delivery`: Delivery by energy-constrained agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section path_uniform
-- Variant "Paths, equal budgets".

/-- The variant's assumptions, as the survey records them: budgets = uniform, direction = undirected, dynamics = static, graph = path. -/
def assumptions_path_uniform : Assumptions :=
  [("budgets", "uniform"), ("direction", "undirected"), ("dynamics", "static"), ("graph", "path")]

/-- **Survey result [Anaya2014Convergecast]** (role "best"), on the variant "Paths, equal budgets", under the assumptions budgets = uniform, direction = undirected, dynamics = static, graph = path: - agents, memory -, time O(k).  Conditions the survey records for this result: agents sorted by position.  Introductory and current best (Lemma 1 and Remark 1): if any schedule exists, so does a regular one in which the agents, in order of position, each push the message as far as their budget allows; computing it agent by agent decides the task, which the paper calls carry. It is a building block of convergecast and broadcast, for which the paper computes the smallest equal budget on a path in linear time (Theorems 1 and 2). -/
def obligation_Anaya2014Convergecast_path_uniform_0 (M : Model) (hassumptions : M.assumptions = assumptions_path_uniform) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.team w))

-- **Survey optimality**: the measure `budget` of the variant "Paths, equal budgets" is tight.  The planner is exact (factor 1).
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

/-- **Survey optimality**: the measure `time` of the variant "Paths, equal budgets" is tight.  Linear in the number of agents. -/
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_time_path_uniform_upper`; the lower half is NOT STATED: the survey records no lower bound on the measure `time` that the model can state.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_time_path_uniform_upper (M : Model) (hassumptions : M.assumptions = assumptions_path_uniform) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.team w))

-- **Open question of the survey**: Is delivery with equal budgets between two nodes of a tree NP-hard or polynomial? Posed in [Anaya2014Convergecast] and again in [Chalopin2013Data]; [Chalopin2021Collaborative] states that on trees delivery is known to be weakly NP-hard, without a reference, in a paper about equal budgets.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end path_uniform

end energy_delivery

end Claims
