module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_whiteboards` of the family `black-hole-search`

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

section dynamic_whiteboards
-- Variant "Dynamic graphs with whiteboards".

/-- The variant's assumptions, as the survey records them: appearance = initial, direction = undirected, dynamics = 1-interval, faults = none, marking = whiteboards, timing = sync. -/
def assumptions_dynamic_whiteboards : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "1-interval"), ("faults", "none"), ("marking", "whiteboards"), ("timing", "sync")]

/-- **Survey result [Kaur2026Dynamic]** (role "best"), on the variant "Dynamic graphs with whiteboards", under the assumptions appearance = initial, direction = undirected, dynamics = 1-interval, faults = none, marking = whiteboards, timing = sync: 6 agents, memory -, time O(m^2).  Conditions the survey records for this result: $\\mu = 1$; co-located agents with distinct identifiers; $O(\\log n)$ bits per agent and per whiteboard; no knowledge of $n$.  Introductory and current best (Theorem 6.3 of arXiv v2). Theorem 3.3 gives nine agents in the same time; [Kaur2026Black] and [Bileski2026Don] cite this nine-agent algorithm from the ICDCN 2025 version. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Kaur2026Dynamic_dynamic_whiteboards_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_whiteboards) : Prop :=
  ClaimT M (Bound.atMost (fun _ => 6)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.edges w ^ 2)))

/-- **Survey lower bound [Kaur2026Dynamic]** on the measure `agents`: at least 4.  Bottleneck: adversarial edge changes.   -/
-- The precondition: Theorem 4.1 with $\\mu = 1$: three agents co-located at a safe node of $K_3$, one node of which is the black hole, fail.
-- The precondition: holds even with unbounded agent memory and unbounded whiteboards.
-- The precondition: agents that know neither $n$ nor $\\mu$ and learn that an edge is missing only by failing to cross it.
-- The precondition: with up to $\\mu$ missing edges per round, $2\\mu+1$ co-located agents fail.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 4` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: Theorem 4.1 of [Kaur2026Dynamic] is an adversary's choice of one graph ($K_3$) and of the edge it removes in each round; the per-instance reading claims the bound on every graph, the small ones included, and on a graph whose only non-home node is one the black hole is located by elimination.
-- The survey's record: bound "4"; preconditions "Theorem 4.1 with $\\mu = 1$: three agents co-located at a safe node of $K_3$, one node of which is the black hole, fail".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Kaur2026Dynamic_dynamic_whiteboards_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_whiteboards) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Dynamic graphs with whiteboards" is tight.  Between 4 and 6 agents when at most one edge is missing per round; with up to $\\mu$ missing edges, between $2\\mu+2$ and $6\\mu$, the upper bound in exponential time.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Dynamic graphs with whiteboards" is unknown.  $O(m^2)$ rounds; no lower bound on time.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: With at most one missing edge per round, do four or five co-located agents suffice? Three do not [Kaur2026Dynamic]. -/
-- Reviewed (hub task 171, `OPEN_STATED` of `scripts/formalize.py`): the question is
-- whether at most five co-located agents solve the problem on every admitted instance
-- ([Kaur2026Dynamic]: six suffice, Theorem 6.3 p. 31; three do not, Theorem 4.1 p. 21).
-- Its four-agent version is the same proposition with the bound 4.  The variant has
-- no model (1-interval dynamics not assembled), so the statement is STATED ONLY.
def open_dynamic_whiteboards_black_hole_search_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_whiteboards) : Prop :=
  ClaimT M (Bound.atMost (fun _ => 5)) Bound.finite Bound.finite Bound.finite

-- **Open question of the survey**: With scattered agents and at most one missing edge per round, do $2\\deg(v_{BH})+1$ or $2\\deg(v_{BH})+2$ agents suffice? $2\\deg(v_{BH})$ do not [Kaur2026Dynamic] and $2\\deg(v_{BH})+3$ do [Bileski2026Don].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: With up to $\\mu$ missing edges per round, can $O(\\mu)$ co-located agents locate the black hole in polynomial time? The known algorithm with $6\\mu$ agents takes exponential time [Kaur2026Dynamic].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end dynamic_whiteboards

end black_hole_search

end Claims
