module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `anonymous` of the family `gathering-graphs`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GatheringGraphs.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering_graphs
-- The survey's problem `gathering-graphs`: Gathering in graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section anonymous
-- Variant "Anonymous agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, timing = sync. -/
def assumptions_anonymous : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("timing", "sync")]

-- **Survey result [Dieudonne2016Anonymous]** (role "best"), on the variant "Anonymous agents", under the assumptions direction = undirected, dynamics = static, faults = none, timing = sync: - agents, memory -, time \\text{poly}(n).  Conditions the survey records for this result: an upper bound on $n$ (for detection).  Introductory and current best; without a bound, gathering without detection in time polynomial in the actual size.
-- Not stated (hub task 265, coordinator ruling of 23 Nov 2026).  The generated model
-- (`Survey/GatheringGraphs/Models/<Variant>.lean`) reads termination `.return`, which selects
-- `Gathers`: a one-round meeting, with no detection, no halting and no declaration; and the
-- start `.delay` supplies no dormant agent and no wake-on-visit (FSYNC, every agent active from
-- round 0).  The model has no message exchange at meetings (`communication := .none`) and no
-- knowledge or advice input.
-- The survey row merges two regimes of [Dieudonne2016Anonymous]: Thm 3.1 (sect. 3, p.5):
-- with a common upper bound N, gathering with detection of every gatherable configuration
-- ("each agent has a unique enhanced view" and two agents have different ordinary views)
-- in time polynomial in N; Thm 4.2 (sect. 4, p.29): without N, gathering without detection
-- in time polynomial in the actual n.  The generic reading `(M.size w + 1) ^ p` over all
-- admitted instances has neither the gatherable class nor N nor detection nor meeting
-- exchange.  Restated as two rows (bound-N with detection, measured in N; no-bound without
-- detection) after the survey entry is split and the model extensions exist.

-- **Survey lower bound [Dieudonne2016Anonymous]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.  
-- Not stated (hub task 265, coordinator ruling of 23 Nov 2026).  The generated model
-- (`Survey/GatheringGraphs/Models/<Variant>.lean`) reads termination `.return`, which selects
-- `Gathers`: a one-round meeting, with no detection, no halting and no declaration; and the
-- start `.delay` supplies no dormant agent and no wake-on-visit (FSYNC, every agent active from
-- round 0).  The model has no message exchange at meetings (`communication := .none`) and no
-- knowledge or advice input.
-- [Dieudonne2016Anonymous] Thm 4.1 (sect. 4, p.15): "no universal algorithm for gathering
-- with detection all gatherable configurations in all graphs" when no bound is known.  The
-- generic `QuestionT M Bound.finite ...` negates a plain-meeting solver on all admitted
-- instances, which symmetric non-gatherable starts already obstruct: a different, weaker
-- statement.  Restated as the negation of a universal detecting solver restricted to the
-- gatherable class, with meeting exchange and wake-on-visit.

-- **Survey optimality**: the measure `team` of the variant "Anonymous agents" is unknown.  Not a team-size question here.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Anonymous agents" is unknown.  Polynomial; exponent not tracked.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end anonymous

end gathering_graphs

end Claims
