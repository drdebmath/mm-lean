module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `known_team` of the family `deciding-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/DecidingAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace deciding_agents
-- The survey's problem `deciding-agents`: Deciding graph properties by mobile agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section known_team
-- Variant "Two or more agents that know their number".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, team = known, timing = sync. -/
def assumptions_known_team : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("team", "known"), ("timing", "sync")]

/-- **Survey result [Fraigniaud2017Decidability]** (role "best"), on the variant "Two or more agents that know their number", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, team = known, timing = sync: - agents, memory -, time \\text{finite}.  Conditions the survey records for this result: every decidable problem.  Introductory and current best (proof of Theorem 3.2 and Section 4): the agents gather by rendezvous with growing guesses of $n$ and of the length of identifiers (Claim 3.3), the agent with the largest identifier draws a map of $G$ using the others as a movable token (Claim 3.4), and every agent then knows the whole configuration. The rendezvous runs DFS walks of up to $2n^n$ rounds each, so the time is finite but exponential. -/
def obligation_Fraigniaud2017Decidability_known_team_0 (M : Model) (hassumptions : M.assumptions = assumptions_known_team) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `memory` of the variant "Two or more agents that know their number" is unknown.  The agents have unlimited memory; no memory bound is studied.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Two or more agents that know their number" is unknown.  Only finiteness is shown; no time bound is studied.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end known_team

end deciding_agents

end Claims
