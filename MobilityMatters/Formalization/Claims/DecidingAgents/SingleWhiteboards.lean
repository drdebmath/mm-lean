module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `single_whiteboards` of the family `deciding-agents`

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

section single_whiteboards
-- Variant "One agent with whiteboards and little memory".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, node-memory = whiteboard, team = single, timing = sync. -/
def assumptions_single_whiteboards : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("node-memory", "whiteboard"), ("team", "single"), ("timing", "sync")]

-- **Survey result [Izumi2022Deciding]** (role "best"), on the variant "One agent with whiteboards and little memory", under the assumptions direction = undirected, dynamics = static, node-memory = whiteboard, team = single, timing = sync: - agents, memory 1, time \\text{poly}(n).  Conditions the survey records for this result: every problem that an agent with $O(n)$ bits of memory decides in polynomial time with $O(1)$-bit whiteboards; no knowledge of $G$.  Introductory and current best (Theorem 1): the agent orders the nodes by a depth-first search in port order that needs only $O(1)$ bits of memory and of whiteboard (Theorem 3), uses the whiteboards along that order as the tape of a Turing machine that simulates the $O(n)$-bit agent, and keeps paths between the positions it needs with $O(1)$ bits per node; $O(1)$ bits of agent memory are then reduced to one by carrying them across an edge one bit per round trip. The overhead is polynomial.
-- Not stated (hub task 192, ruling of 18 Nov 2026, Q3 W-a): the variant has no model;
-- `node-memory = whiteboard` is not assembled (`Assemble/DecidingAgents.lean`, the comment
-- "Not assembled").  [Izumi2022Deciding] Thm 1, p.2 (PAGT(1, Θ(1)) = PAGT(Θ(n), Θ(1))) and
-- Thm 2 / Lemma 4, p.16 (Parity ∉ PAGT(0, Θ(1))) need a whiteboard engine (agent states 2^g,
-- node storage of h bits initialised 0).  The earlier generic reading of the lower bound,
-- `Needs M bits 1`, said that every 0-bit algorithm fails on every instance, which is false
-- (an agent that answers at once decides a trivial problem); the source's claim is that each
-- 0-bit algorithm fails on some instance of parity.  The survey's memory should read "at most
-- 1 bit".  Source gap (tracker note): Lemma 4 cites [Cohen2008Label] §4, which is about
-- pre-assigned read-only colours, for writable zero-initialised whiteboards.

-- **Survey lower bound [Izumi2022Deciding]** on the measure `memory`: at least 1.  Bottleneck: memory.  
-- Not stated (hub task 192, ruling of 18 Nov 2026, Q3 W-a): the variant has no model;
-- `node-memory = whiteboard` is not assembled (`Assemble/DecidingAgents.lean`, the comment
-- "Not assembled").  [Izumi2022Deciding] Thm 1, p.2 (PAGT(1, Θ(1)) = PAGT(Θ(n), Θ(1))) and
-- Thm 2 / Lemma 4, p.16 (Parity ∉ PAGT(0, Θ(1))) need a whiteboard engine (agent states 2^g,
-- node storage of h bits initialised 0).  The earlier generic reading of the lower bound,
-- `Needs M bits 1`, said that every 0-bit algorithm fails on every instance, which is false
-- (an agent that answers at once decides a trivial problem); the source's claim is that each
-- 0-bit algorithm fails on some instance of parity.  The survey's memory should read "at most
-- 1 bit".  Source gap (tracker note): Lemma 4 cites [Cohen2008Label] §4, which is about
-- pre-assigned read-only colours, for writable zero-initialised whiteboards.

-- **Survey optimality**: the measure `memory` of the variant "One agent with whiteboards and little memory" is tight.  One bit suffices and zero bits do not.
-- Not stated (hub task 192, ruling of 18 Nov 2026, Q3 W-a): the variant has no model;
-- `node-memory = whiteboard` is not assembled (`Assemble/DecidingAgents.lean`, the comment
-- "Not assembled").  [Izumi2022Deciding] Thm 1, p.2 (PAGT(1, Θ(1)) = PAGT(Θ(n), Θ(1))) and
-- Thm 2 / Lemma 4, p.16 (Parity ∉ PAGT(0, Θ(1))) need a whiteboard engine (agent states 2^g,
-- node storage of h bits initialised 0).  The earlier generic reading of the lower bound,
-- `Needs M bits 1`, said that every 0-bit algorithm fails on every instance, which is false
-- (an agent that answers at once decides a trivial problem); the source's claim is that each
-- 0-bit algorithm fails on some instance of parity.  The survey's memory should read "at most
-- 1 bit".  Source gap (tracker note): Lemma 4 cites [Cohen2008Label] §4, which is about
-- pre-assigned read-only colours, for writable zero-initialised whiteboards.

-- **Survey optimality**: the measure `time` of the variant "One agent with whiteboards and little memory" is unknown.  Polynomial overhead; no lower bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end single_whiteboards

end deciding_agents

end Claims
