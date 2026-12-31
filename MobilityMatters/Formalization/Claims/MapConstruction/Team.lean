module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `team` of the family `map-construction`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MapConstruction.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace map_construction
-- The survey's problem `map-construction`: Map construction
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section team
-- Variant "Identical agents with whiteboards".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, marking = whiteboards, team = many. -/
def assumptions_team : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("marking", "whiteboards"), ("team", "many")]

/-- **Survey result [Das2007Map]** (role "introductory"), on the variant "Identical agents with whiteboards", under the assumptions direction = undirected, dynamics = static, marking = whiteboards, team = many: - agents, memory -, time O(km).  Conditions the survey records for this result: each agent knows $n$ or $k$; $O(\\log n)$ bits per whiteboard.  Algorithm MERGE-TREE (Theorems 5.1 to 5.3): solves the problem whenever $\\gcd(n,k) = 1$, and every agent terminates explicitly, also on instances it cannot solve. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Das2007Map_team_0 (M : Model) (hassumptions : M.assumptions = assumptions_team) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.team w * M.edges w)))

/-- **Survey result [Das2007Map]** (role "best"), on the variant "Identical agents with whiteboards", under the assumptions direction = undirected, dynamics = static, marking = whiteboards, team = many: - agents, memory -, time O(m\\log k).  Conditions the survey records for this result: each agent knows $\\gcd(n,k)$ and $n$ or $k$ (for instance both $n$ and $k$); $\\gcd(n,k) = 1$; $O(\\log n)$ bits per whiteboard.  Algorithm Explore-&-Capture (Theorems 6.1 and 6.2): at most $\\log k$ phases of $O(m)$ moves each. -/
-- Restated by review (coordinator, 29 Dec 2026): `O(m (log₂ k + 1))` moves, `log₂` rounded down.
-- [Das2007Map] Theorem 6.2 has `O(m log k)`, which is false at `k = 1`: one agent has to cross the edges
-- (`Das2007Map_team_1_printed_false`).  For `k ≥ 2` the printed bound holds (`Das2007Map_team_1_two`).
def obligation_Das2007Map_team_1 (M : Model) (hassumptions : M.assumptions = assumptions_team) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => M.edges w * (Nat.log2 (M.team w) + 1)))

/-- **Survey lower bound [Das2007Map]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.   -/
-- The precondition: $\\gcd(n,k) > 1$: on a symmetric graph such as a ring the agents can be placed symmetrically, so that no deterministic algorithm elects a leader (Lemma 2.2, derived from earlier results on election and rendezvous).
-- The precondition: map construction, leader election, labelling the nodes and rendezvous are solvable on exactly the same instances (Theorem 2.1).
-- The precondition: agents that know neither $n$ nor $k$ cannot solve every solvable instance (Lemma 2.1).
-- The precondition: some instances with $\\gcd(n,k) > 1$ are solvable, e.g. a tree with an odd number of nodes.
-- [Das2007Map] Lemma 2.2, p. 38: "For k agents dispersed in a graph of size n, the LMC
-- problem is not solvable in arbitrary graphs, unless gcd(n, k) = 1."  Solvability is per
-- instance (p. 38, sect. 2.2: an instance is solvable if some deterministic algorithm
-- succeeds in every execution on that instance), so the statement is per instance: for
-- every n and k with gcd(n, k) > 1 there is an instance of size n with k agents that no
-- algorithm solves, not even one built for it that knows n, k and the graph.  `QuestionOn`
-- with the class `(· = w)` says that no algorithm admitting `w` meets the goal on `w`;
-- `QuestionOn.Inhabited` rules out the vacuous case.  `1 ≤ k ≤ n`: the agents are
-- dispersed, each starting from a distinct node (p. 37, sect. 2.1).  It is not "every
-- instance with gcd(n, k) > 1 is unsolvable": the survey's last precondition (a tree with
-- an odd number of nodes) rules that out.  Witness (pp. 38-39): a ring of n nodes (one
-- edge for n = 2) with rotation-invariant ports; put d = gcd(n, k) and place k/d agents
-- in each of d congruent arcs of n/d nodes.  Rotation by n/d maps the placement to itself
-- and fixes no node; in the lockstep execution no two symmetric agents share a
-- whiteboard, so no leader is elected, and Theorem 2.1 (p. 38) rules out LMC.
-- Report only, not stated: Theorem 2.1 (LMC, election, labelling and rendezvous are
-- solvable on the same instances), Lemma 2.1 (agents that know neither n nor k cannot
-- solve every solvable instance), and that some instances with gcd(n, k) > 1 are
-- solvable.  TEMPLATE over the abstract `Model`, like the variant's other rows: the
-- family has no generated model yet.  The intended model (a separate model task): the
-- GraphAgents engine with marking = whiteboards with fair mutual exclusion, asynchronous
-- timing, anonymous identical agents, a dispersed start and an LMC goal; on it the
-- non-vacuity checks are `QuestionOn.Inhabited` for every such (n, k) and a solved
-- instance with gcd(n, k) = 1.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 68).
def obligation_lb_Das2007Map_team_0 (M : Model) (hassumptions : M.assumptions = assumptions_team) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → 1 < Nat.gcd n k → ∃ w : M.World, M.size w = n ∧ M.team w = k ∧ QuestionOn.Inhabited M (· = w) ∧ QuestionOn M (· = w) Bound.finite Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Identical agents with whiteboards" is unknown.  No lower bound on the number of moves is stated in [Das2007Map].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end team

end map_construction

end Claims
