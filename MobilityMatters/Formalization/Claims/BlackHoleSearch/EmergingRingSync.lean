module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `emerging_ring_sync` of the family `black-hole-search`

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

section emerging_ring_sync
-- Variant "Eventually emerging black hole, synchronous agents, oriented ring".

/-- The variant's assumptions, as the survey records them: appearance = eventual, direction = undirected, dynamics = static, faults = none, knowledge = sod, timing = sync, topology = ring. -/
def assumptions_emerging_ring_sync : Assumptions :=
  [("appearance", "eventual"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("knowledge", "sod"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [Bonnet2026Searching]** (role "best"), on the variant "Eventually emerging black hole, synchronous agents, oriented ring", under the assumptions appearance = eventual, direction = undirected, dynamics = static, faults = none, knowledge = sod, timing = sync, topology = ring: 3 agents, memory -, time O(n).  Conditions the survey records for this result: knows $n$ (level 0 of this problem); $n \\ge 5$; smaller rings are handled separately.  Introductory and current best (Algorithm A3, Theorem 4): at most $4n$ rounds after the appearance. Without knowing $n$, three agents need $O(n^2)$ rounds (Algorithm A4, Theorem 5); three agents with one pebble need $4n$ rounds (Algorithm A2, Theorem 3); four agents need $3n$ rounds, as two pairs that never meet, each performing a cautious walk (Algorithm A1, Theorem 2). -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Bonnet2026Searching_emerging_ring_sync_0 (M : Model) (hassumptions : M.assumptions = assumptions_emerging_ring_sync) : Prop :=
  ClaimT M (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey lower bound [Bonnet2026Searching]** on the measure `agents`: at least 3.  Bottleneck: agents lost in the black hole.   -/
-- The precondition: two agents may be together only at the home base, or one appearance destroys both; one agent then cannot tell whether the other died at distance 1 or at distance 2 from the home base (Theorem 1).
-- The precondition: a ring of $n \\ge 5$ nodes.
-- The precondition: holds even with a safe home base, whiteboards, knowledge of $n$ and implicit termination.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: Theorem 1 of [Bonnet2026Searching] is an adversary's choice of the time and the node of the appearance on a ring large enough that a survivor cannot tell whether the other agent died at distance 1 or 2; the per-instance reading claims the bound on every ring, the small ones included.
-- The survey's record: bound "3"; preconditions "two agents may be together only at the home base, or one appearance destroys both; ...".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Bonnet2026Searching_emerging_ring_sync_0 (M : Model) (hassumptions : M.assumptions = assumptions_emerging_ring_sync) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Eventually emerging black hole, synchronous agents, oriented ring" is tight.  Exactly 3. -/
def obligation_optimal_agents_emerging_ring_sync (M : Model) (hassumptions : M.assumptions = assumptions_emerging_ring_sync) : Prop :=
  AgentComplexityIs M 3

-- **Survey optimality**: the measure `time` of the variant "Eventually emerging black hole, synchronous agents, oriented ring" is unknown.  $4n$ rounds; no time lower bound is proved.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is one algorithm optimal in every respect at once: three agents, no knowledge of $n$, no pebble and $O(n)$ rounds? Left open by [Bonnet2026Searching].
-- Not stated (hub task 172, ruling of 18 Nov 2026): no knowledge level without `n`.
-- Every algorithm of the engine is told the size (`AlgoOf`, `Assemble/BlackHole.lean:47`;
-- `KnownAlgo`, `SodAlgo`, `MapAlgo` all take `n`), so "no knowledge of $n$" is not
-- expressible in this model, and the engine has no pebble (`marking` has no pebble value).
-- The earlier comment said that the question asks for a bound, which is not the obstacle.

end emerging_ring_sync

end black_hole_search

end Claims
