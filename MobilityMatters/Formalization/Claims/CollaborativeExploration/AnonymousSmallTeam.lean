module

public import MobilityMatters.Formalization.CollaborativeBounds

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `anonymous_small_team` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CollaborativeExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds

namespace collaborative_exploration
-- The survey's problem `collaborative-exploration`: Collaborative exploration
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section anonymous_small_team
-- Variant "Anonymous graphs, a team of constant-memory agents".

/-- The variant's assumptions, as the survey records them: communication = local, connectivity = free, direction = undirected, dynamics = static, timing = sync. -/
def assumptions_anonymous_small_team : Assumptions :=
  [("communication", "local"), ("connectivity", "free"), ("direction", "undirected"), ("dynamics", "static"), ("timing", "sync")]

-- **Survey result [Disser2019Pebbles]** (role "best"), on the variant "Anonymous graphs, a team of constant-memory agents", under the assumptions communication = local, connectivity = free, direction = undirected, dynamics = static, timing = sync: - agents, memory O(1)\\ \\text{bits each},\\ O(\\log\\log n)\\ \\text{agents}, time n^{O(1)}.  Conditions the survey records for this result: $n$ unknown.  Introductory and current best. One agent walks, the others act as pebbles.
-- Not stated (hub task 180, ruling of 19 Nov 2026): false in the model.  [Disser2019Pebbles]
-- Cor. 10 (p.21) is for finite automata that read the entry port as input, not memory
-- (sect. 2.2.1, p.6; sect. 3, p.10).  The engine charges the entry port: it is program-written
-- memory (`GraphAgentMem.entry`, counted in `usedMemory`).  On the star with N leaves rooted at
-- the centre, C (log log N + 1) agents of at most B bits leave the centre by (log N)^O(1) ports,
-- so a leaf is never visited (D2, engine finding E6).  As generated it was also false by the
-- label charge of `.powTeam 2` (D1).  Restate after a free entry port is modelled (follow-up F-a).

/-- **Survey lower bound [Disser2019Pebbles]** on the measure `memory`: at least \\Omega(\\log\\log n)\\ \\text{agents}.  Bottleneck: trap graphs.   -/
-- The precondition: each agent has $O((\\log n)^{1-\\varepsilon})$ bits.
-- The precondition: deterministic.
-- The bound concerns the input team, with a per-agent memory condition.
def obligation_lb_Disser2019Pebbles_anonymous_small_team_0 (M : Model) (hassumptions : M.assumptions = assumptions_anonymous_small_team) : Prop :=
  AgentLower M

-- **Survey optimality**: the measure `memory` of the variant "Anonymous graphs, a team of constant-memory agents" is tight.  $\\Theta(\\log\\log n)$ agents with $O(1)$ bits.
-- Not stated (hub task 180, ruling of 19 Nov 2026): false in the model.  [Disser2019Pebbles]
-- Cor. 10 (p.21) is for finite automata that read the entry port as input, not memory
-- (sect. 2.2.1, p.6; sect. 3, p.10).  The engine charges the entry port: it is program-written
-- memory (`GraphAgentMem.entry`, counted in `usedMemory`).  On the star with N leaves rooted at
-- the centre, C (log log N + 1) agents of at most B bits leave the centre by (log N)^O(1) ports,
-- so a leaf is never visited (D2, engine finding E6).  As generated it was also false by the
-- label charge of `.powTeam 2` (D1).  Restate after a free entry port is modelled (follow-up F-a).
-- The lower half (obligation_lb_Disser2019Pebbles_anonymous_small_team_0) stays STATED ONLY
-- (D3: the engine view adds `arrival` and the co-located lights).

-- **Survey optimality**: the measure `time` of the variant "Anonymous graphs, a team of constant-memory agents" is unknown.  Polynomial; exponent not tracked.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end anonymous_small_team

end collaborative_exploration

end Claims
