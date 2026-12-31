module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_async_perpetual_crash` of the family `exploration-luminous`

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

section ring_async_perpetual_crash
-- Variant "Rings, ASYNC, perpetual, up to $f$ crashes, $\\varphi = 1$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = crash, goal = perpetual, memory = lights, network = ring, scheduler = async. -/
def assumptions_ring_async_perpetual_crash : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "crash"), ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async")]

/-- **Survey result [Ooshita2024Crash]** (role "best"), on the variant "Rings, ASYNC, perpetual, up to $f$ crashes, $\\varphi = 1$", under the assumptions direction = undirected, dynamics = static, faults = crash, goal = perpetual, memory = lights, network = ring, scheduler = async: 3f+3 agents, 2f+2 colours, memory -, time -.  Introductory and current best: $f + 1$ groups of three, each running the fault-free algorithm of [Ooshita2022Ring] with its own pair of colours. -/
-- The source's bounds are in the number of crashes `f`; the model fixes the budget at `f = 1`
-- (the variant's `crashes := 1`), so they are stated at that budget.
def obligation_Ooshita2024Crash_ring_async_perpetual_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_perpetual_crash) : Prop :=
  Claim M (Bound.atMost (fun w => 6)) (Bound.atMost (fun w => 4)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Ooshita2024Crash]** on the measure `agents`: at least 3f+3.  Bottleneck: indistinguishable crashes.  
-- The precondition: any number of colours, SSYNC (hence ASYNC).
-- The precondition: a slow robot looks crashed; robots must leave a group of three behind each apparent crash, so $f$ dispersed crashes force $f + 1$ groups of the fault-free minimum of three.
-- The bound 3f+3 mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, perpetual, up to $f$ crashes, $\\varphi = 1$" is tight.  $3f + 3$.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `colours` of the variant "Rings, ASYNC, perpetual, up to $f$ crashes, $\\varphi = 1$" is unknown.  No lower bound on colours.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end ring_async_perpetual_crash

end exploration_luminous

end Claims
