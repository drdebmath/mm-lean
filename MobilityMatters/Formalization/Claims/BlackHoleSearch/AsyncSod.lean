module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async_sod` of the family `black-hole-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BlackHoleSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace black_hole_search
-- The survey's problem `black-hole-search`: Black hole search
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section async_sod
-- Variant "Whiteboards and sense of direction".

/-- The variant's assumptions, as the survey records them: appearance = initial, direction = undirected, dynamics = static, faults = none, knowledge = sod, marking = whiteboards. -/
def assumptions_async_sod : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("knowledge", "sod"), ("marking", "whiteboards")]

/-- **Survey result [Dobrev2006Searching]** (role "best"), on the variant "Whiteboards and sense of direction", under the assumptions appearance = initial, direction = undirected, dynamics = static, faults = none, knowledge = sod, marking = whiteboards: 2 agents, memory -, time O(n^2).  Introductory and current best. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Dobrev2006Searching_async_sod_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_sod) : Prop :=
  ClaimT M (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2)))

/-- **Survey lower bound [Dobrev2006Searching]** on the measure `agents`: at least 2.  Bottleneck: agents lost in the black hole.   -/
-- The precondition: a single agent never suffices.
-- Audit of 24 Oct (`PER_INSTANCE_OK` of `scripts/formalize.py`): the statement
-- is per instance -- every algorithm within the bound fails in every admitted
-- instance of the class -- and that is the survey's claim here: the survey's bound is per instance: on every simple 2-connected graph (three nodes or more) a single agent either never enters an unexplored node, and then cannot tell two candidate nodes apart, or the adversary puts the black hole on the first node it enters (`BlackHoleSearch.Proofs.paperGraph_needs_two`).
def obligation_lb_Dobrev2006Searching_async_sod_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_sod) : Prop :=
  Needs M (fun alg _ => M.agents alg) 2

/-- **Survey optimality**: the measure `agents` of the variant "Whiteboards and sense of direction" is tight.  Two agents. -/
def obligation_optimal_agents_async_sod (M : Model) (hassumptions : M.assumptions = assumptions_async_sod) : Prop :=
  AgentComplexityIs M 2

/-- **Survey optimality**: the measure `time` of the variant "Whiteboards and sense of direction" is tight.  $\\Theta(n^2)$. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_time_async_sod_upper`; the lower half is NOT STATED: the survey records no lower bound on the measure `time` that the model can state.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_time_async_sod_upper (M : Model) (hassumptions : M.assumptions = assumptions_async_sod) : Prop :=
  ClaimT M (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2)))

end async_sod

end black_hole_search

end Claims
