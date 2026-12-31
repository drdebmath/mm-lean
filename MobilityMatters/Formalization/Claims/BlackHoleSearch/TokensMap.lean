module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tokens_map` of the family `black-hole-search`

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

section tokens_map
-- Variant "Tokens and a map".

/-- The variant's assumptions, as the survey records them: appearance = initial, direction = undirected, dynamics = static, faults = none, knowledge = map, marking = tokens. -/
def assumptions_tokens_map : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("knowledge", "map"), ("marking", "tokens")]

/-- **Survey result [Flocchini2012PingPong]** (role "best"), on the variant "Tokens and a map", under the assumptions appearance = initial, direction = undirected, dynamics = static, faults = none, knowledge = map, marking = tokens: 2 agents, memory -, time \\Theta(n\\log n).  Conditions the survey records for this result: one identical pebble per agent.  Introductory and current best. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Flocchini2012PingPong_tokens_map_0 (M : Model) (hassumptions : M.assumptions = assumptions_tokens_map) : Prop :=
  ClaimT M (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w * Nat.log2 (M.size w))))

/-- **Survey lower bound [Dobrev2006Searching]** on the measure `agents`: at least 2.  Bottleneck: agents lost in the black hole.   -/
-- The precondition: a single agent never suffices.
-- Audit of 24 Oct (`PER_INSTANCE_OK` of `scripts/formalize.py`): the statement
-- is per instance -- every algorithm within the bound fails in every admitted
-- instance of the class -- and that is the survey's claim here: the survey's bound is per instance: on every simple 2-connected graph (three nodes or more) a single agent either never enters an unexplored node, and then cannot tell two candidate nodes apart, or the adversary puts the black hole on the first node it enters (`BlackHoleSearch.Proofs.paperGraph_needs_two`).
def obligation_lb_Dobrev2006Searching_tokens_map_0 (M : Model) (hassumptions : M.assumptions = assumptions_tokens_map) : Prop :=
  Needs M (fun alg _ => M.agents alg) 2

/-- **Survey optimality**: the measure `agents` of the variant "Tokens and a map" is tight.  Two agents. -/
def obligation_optimal_agents_tokens_map (M : Model) (hassumptions : M.assumptions = assumptions_tokens_map) : Prop :=
  AgentComplexityIs M 2

/-- **Survey optimality**: the measure `time` of the variant "Tokens and a map" is tight.  Same as with whiteboards. -/
-- The Ω half is the source's, not a survey lower bound (hub task 173, TM4): the survey
-- records no lower bound on `time` for this variant.  [Flocchini2012PingPong] p. 22:
-- "BHS cannot be solved with fewer agents or (asymptotically) fewer moves [12]", that is
-- [Dobrev2006Searching] Theorem 5.3 (pp. 24-25, "cost O(n log n), and this is optimal"),
-- whose Ω(n log n) is [Dobrev2007Ring] Theorem 1 on rings; a tokenized protocol is a
-- whiteboard protocol (`tokenize`, `Assemble/BlackHole.lean:360-375`) and the rings are
-- admitted instances, so the Ω half transfers (proof follows hub task 339).
-- Read on the admitted instances (`ThetaBoundTimeT`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
def obligation_optimal_time_tokens_map (M : Model) (hassumptions : M.assumptions = assumptions_tokens_map) : Prop :=
  ThetaBoundTimeT M (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w * Nat.log2 (M.size w)))) (fun w => (M.size w * Nat.log2 (M.size w)))

end tokens_map

end black_hole_search

end Claims
