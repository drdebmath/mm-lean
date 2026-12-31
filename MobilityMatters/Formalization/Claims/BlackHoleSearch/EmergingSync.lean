module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `emerging_sync` of the family `black-hole-search`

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

section emerging_sync
-- Variant "Eventually emerging black hole, synchronous agents, arbitrary graphs".

/-- The variant's assumptions, as the survey records them: appearance = eventual, direction = undirected, dynamics = static, faults = none, timing = sync. -/
def assumptions_emerging_sync : Assumptions :=
  [("appearance", "eventual"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("timing", "sync")]

/-- **Survey result [Kaur2026Black]** (role "best"), on the variant "Eventually emerging black hole, synchronous agents, arbitrary graphs", under the assumptions appearance = eventual, direction = undirected, dynamics = static, faults = none, timing = sync: 4 agents, memory -, time \\mathrm{poly}(n).  Conditions the survey records for this result: knows $n$ (level 0 of this problem); without it, polynomial time if the black hole appears within polynomial time (Remark 3.1); $O(\\log n)$ bits of memory per agent.  Introductory and current best (Theorem 3.1, Remark 3.2): the agents follow a universal exploration sequence and replace each move by a cautious chain movement, after which the two pairs of agents stand on two adjacent nodes; the time is the length of a universal exploration sequence for $n$ nodes. Any single-agent exploration can be simulated in the same way (Remark 3.3); with depth-first search and $O(\\log\\Delta)$ bits of storage per node it takes $O(m)$ rounds. A preprint. -/
-- The survey writes the time as a polynomial of unstated degree (or a soft-O,
-- `\\mathrm{poly}(n)`), so the bound has an existential exponent `p`: the time is
-- `O((M.size + 1) ^ p)` for one `p`.
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Kaur2026Black_emerging_sync_0 (M : Model) (hassumptions : M.assumptions = assumptions_emerging_sync) : Prop :=
  ∃ p : ℕ, ClaimT M (Bound.atMost (fun _ => 4)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w + 1) ^ p))

/-- **Survey lower bound [Bonnet2026Searching]** on the measure `agents`: at least 3.  Bottleneck: agents lost in the black hole.   -/
-- The precondition: ring bound (Theorem 1 of [Bonnet2026Searching]): a ring is a graph, and the bound holds even with whiteboards, knowledge of $n$ and an oriented ring.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the ring bound of [Bonnet2026Searching], Theorem 1, carried to the graphs: the adversary chooses the graph (a large enough ring), so the reading is the variant's, not each graph's.
-- The survey's record: bound "3"; preconditions "ring bound (Theorem 1 of [Bonnet2026Searching]): a ring is a graph, ...".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Bonnet2026Searching_emerging_sync_0 (M : Model) (hassumptions : M.assumptions = assumptions_emerging_sync) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Eventually emerging black hole, synchronous agents, arbitrary graphs" is tight.  3 or 4. -/
-- The survey records "3 or 4": four agents suffice and two do not; whether three
-- suffice on arbitrary graphs is open.  Upper half: [Kaur2026Black], Theorem 3.1, p. 23
-- (four agents, polynomial time, n known; a preprint).  Lower half:
-- [Bonnet2026Searching], Theorem 1, p. 7 (no algorithm with only two synchronized
-- agents, even with a safe home base, whiteboards and the knowledge of n; proved on
-- rings, which are graphs), uniform over the instances of the variant.
-- The statement is the conjunction of: `obligation_Kaur2026Black_emerging_sync_0`, `obligation_lb_Bonnet2026Searching_emerging_sync_0`.
def obligation_optimal_agents_emerging_sync (M : Model) (hassumptions : M.assumptions = assumptions_emerging_sync) : Prop :=
  (∃ p : ℕ, ClaimT M (Bound.atMost (fun _ => 4)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w + 1) ^ p))) ∧ QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Eventually emerging black hole, synchronous agents, arbitrary graphs" is unknown.  No time lower bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Do three synchronous agents suffice on arbitrary graphs [Kaur2026Black]? -/
def open_emerging_sync_black_hole_search_0 (M : Model) (hassumptions : M.assumptions = assumptions_emerging_sync) : Prop :=
  Question M (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite

end emerging_sync

end black_hole_search

end Claims
