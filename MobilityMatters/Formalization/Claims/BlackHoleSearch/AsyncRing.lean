module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async_ring` of the family `black-hole-search`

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

section async_ring
-- Variant "Asynchronous agents with whiteboards in a ring".

/-- The variant's assumptions, as the survey records them: appearance = initial, direction = undirected, dynamics = static, faults = none, marking = whiteboards, topology = ring. -/
def assumptions_async_ring : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("marking", "whiteboards"), ("topology", "ring")]

/-- **Survey result [Dobrev2007Ring]** (role "best"), on the variant "Asynchronous agents with whiteboards in a ring", under the assumptions appearance = initial, direction = undirected, dynamics = static, faults = none, marking = whiteboards, topology = ring: 2 agents, memory -, time 2n\\log n+O(n).  Conditions the survey records for this result: co-located agents; $n$ known; $O(\\log n)$-bit whiteboards.  Introductory and current best (Algorithm DIVIDE, Theorems 2 and 3), size-optimal and cost-optimal within a factor of two; works in unoriented rings, since co-located agents agree on a direction through the whiteboard. -/
-- The survey writes the time as a leading term plus an O-term (`2n\\log n+O(n)`), so the
-- bound keeps the leading term exactly: the time is at most `E + C·G + C` for
-- some constant `C`, with `E` the leading term and `G` the argument of the O.
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Dobrev2007Ring_async_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_ring) : Prop :=
  ∃ C : ℕ, ClaimT M (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) (Bound.atMost (fun w => ((2 * M.size w) * Nat.log2 (M.size w)) + C * (M.size w) + C))

/-- **Survey lower bound [Dobrev2007Ring]** on the measure `agents`: at least 2.  Bottleneck: agents lost in the black hole.   -/
-- The precondition: at least one agent enters the black hole.
-- Audit of 24 Oct (`PER_INSTANCE_OK` of `scripts/formalize.py`): the statement
-- is per instance -- every algorithm within the bound fails in every admitted
-- instance of the class -- and that is the survey's claim here: the survey's bound is per instance: on every simple 2-connected graph (three nodes or more) a single agent either never enters an unexplored node, and then cannot tell two candidate nodes apart, or the adversary puts the black hole on the first node it enters (`BlackHoleSearch.Proofs.paperGraph_needs_two`).
def obligation_lb_Dobrev2007Ring_async_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_ring) : Prop :=
  Needs M (fun alg _ => M.agents alg) 2

/-- **Survey lower bound [Dobrev2007Ring]** on the measure `time`: at least \\Omega(n\\log n).  Bottleneck: asynchrony.   -/
-- The precondition: Theorem 1: $(n-1)\\log(n-1)+O(n)$ moves, whatever the number of agents.
-- The precondition: an adversarial scheduler delays moves along edges.
-- The precondition: holds also for dispersed agents in oriented rings (Theorem 8).
def obligation_lb_Dobrev2007Ring_async_ring_1 (M : Model) (hassumptions : M.assumptions = assumptions_async_ring) : Prop :=
  NeedsOmegaTime M (fun w => (M.size w * Nat.log2 (M.size w)))

-- **Survey lower bound [Dobrev2007Ring]** on the measure `agents`: at least \\text{impossible}.  Bottleneck: asynchrony.  
-- The precondition: if $n$ is unknown: no deterministic protocol always terminates correctly.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Question M Bound.finite Bound.finite Bound.finite Bound.finite` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the precondition is about what the **agents** know, not about the instance: the variant's agents know `n` (the survey's level 0 of `knowledge`, "$n$ is known"), and with `n` known two agents locate the black hole on every ring (`BlackHoleRingTwoAgents.two_agents_solve_ringL`), so the unconditional reading is false of the variant; the impossibility without `n` is proved in the papers' model (`BlackHoleSearch.Proofs.lb_unknown_n_async_ring`, [Dobrev2007Ring] Lemma 2), where the algorithm is one protocol for every ring.
-- The survey's record: bound "\\text{impossible}"; preconditions "if $n$ is unknown: no deterministic protocol always terminates correctly".
-- The Framework cannot state the record, so no proposition is stated for it;
-- the survey's own words are in the text above.

/-- **Survey optimality**: the measure `agents` of the variant "Asynchronous agents with whiteboards in a ring" is tight.  Two. -/
def obligation_optimal_agents_async_ring (M : Model) (hassumptions : M.assumptions = assumptions_async_ring) : Prop :=
  AgentComplexityIs M 2

/-- **Survey optimality**: the measure `time` of the variant "Asynchronous agents with whiteboards in a ring" is tight.  $\\Theta(n\\log n)$ moves; the constants differ by a factor of two. -/
-- Read on the admitted instances (`ThetaBoundTimeT`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
def obligation_optimal_time_async_ring (M : Model) (hassumptions : M.assumptions = assumptions_async_ring) : Prop :=
  ThetaBoundTimeT M (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w * Nat.log2 (M.size w)))) (fun w => (M.size w * Nat.log2 (M.size w)))

end async_ring

end black_hole_search

end Claims
