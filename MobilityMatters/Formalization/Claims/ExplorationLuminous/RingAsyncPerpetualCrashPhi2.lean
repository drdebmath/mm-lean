module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_async_perpetual_crash_phi2` of the family `exploration-luminous`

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

section ring_async_perpetual_crash_phi2
-- Variant "Rings, ASYNC, perpetual, up to $f$ crashes, $\\varphi \\ge 2$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = crash, goal = perpetual, memory = lights, network = ring, scheduler = async, visibility = phi-2. -/
def assumptions_ring_async_perpetual_crash_phi2 : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "crash"), ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async"), ("visibility", "phi-2")]

/-- **Survey result [Ooshita2024Crash]** (role "best"), on the variant "Rings, ASYNC, perpetual, up to $f$ crashes, $\\varphi \\ge 2$", under the assumptions direction = undirected, dynamics = static, faults = crash, goal = perpetual, memory = lights, network = ring, scheduler = async, visibility = phi-2: 2f+2 agents, 2f+2 colours, memory -, time -.  Introductory and current best: $f + 1$ pairs running the two-robot algorithm of [Nagahama2023Ring]. -/
-- The source's bounds are in the number of crashes `f`; the model fixes the budget at `f = 1`
-- (the variant's `crashes := 1`), so they are stated at that budget.
-- The source assumes n ≥ 5 for φ ≥ 2 ([Ooshita2024Crash] Theorem 11, p.12:12: "on
-- rings with n ≥ 3 (resp., n ≥ 5) if φ = 1 (resp., φ ≥ 2)"); the model admits n ≥ 3.
-- The row is stated on the source's range (hub task #247).
def obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_async_perpetual_crash_phi2) : Prop :=
  ClaimOn M (fun w => 5 ≤ M.size w) (Bound.atMost (fun w => 4)) (Bound.atMost (fun w => 4)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Ooshita2024Crash]** on the measure `agents`: at least 2f+2.  Bottleneck: indistinguishable crashes.  
-- The precondition: any number of colours, SSYNC (hence ASYNC).
-- The precondition: $f + 1$ groups of the fault-free minimum of two.
-- The bound 2f+2 mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, perpetual, up to $f$ crashes, $\\varphi \\ge 2$" is tight.  $2f + 2$.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `colours` of the variant "Rings, ASYNC, perpetual, up to $f$ crashes, $\\varphi \\ge 2$" is unknown.  No lower bound on colours.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end ring_async_perpetual_crash_phi2

end exploration_luminous

end Claims
