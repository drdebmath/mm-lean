module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `limited_async` of the family `convergence`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Convergence.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace convergence
-- The survey's problem `convergence`: Convergence
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section limited_async
-- Variant "Limited visibility, asynchronous".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent. -/
def assumptions_limited_async : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent")]

-- **Survey result [Katreniak2011Convergence]** (role "introductory"), on the variant "Limited visibility, asynchronous", under the assumptions body = point, faults = none, opacity = transparent: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: 1-ASYNC.  Theorem 7, in 1-bounded asynchrony: while a robot goes from its Look to the end of its move, no other robot makes more than one Look; non-rigid moves, no multiplicity detection. The same paper solves unlimited-visibility ASYNC convergence without multiplicity detection (move halfway towards the furthest robot), and it states that the appendix of its full version (not read) proves that the algorithm of [Ando1999Convergence] fails in 1-bounded asynchrony.
-- Not stated (reviewed result, hub task 189, coordinator ruling of 19 Nov 2026): no k-ASYNC
-- scheduler and no connected start.  [Katreniak2011Convergence] Thm 7 (p.135) is for a
-- 1-bounded scheduler (p.128: "from the moment one robot observes the current situation to the
-- moment it finishes its movement, no other robot performs more than k starts of the full
-- activation cycles", k = 1).
-- The plane engine cannot state the source's model (engine finding PE5): it has no bounded-
-- asynchrony scheduler (`Assemble/Plane/Assumptions/Model/Scheduler/`: Async, Fsync, Sequential,
-- Ssync), and the variant's assumption list omits the scheduler, which the engine reads as its
-- level-0 value, full ASYNC.  Over full ASYNC the row is [Kirkpatrick2024Separating] §8 Q2
-- (arXiv p.37), an OPEN question.  Both sources also assume a connected start ([Katreniak2011
-- Convergence] p.128 "with the initial visibility graph being connected"; [Kirkpatrick2024
-- Separating] §2.4 p.10 "starting from an arbitrary connected configuration"); the family's
-- start is `True`, and with a disconnected start (two robots at distance > V) every algorithm
-- fails.  Needs a k-ASYNC scheduler with parameter k and a connected-start condition for
-- `convergence` (planned follow-ups of hub task 189); then restate over the k-ASYNC model.

-- **Survey result [Kirkpatrick2024Separating]** (role "best"), on the variant "Limited visibility, asynchronous", under the assumptions body = point, faults = none, opacity = transparent: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: k-ASYNC for any fixed bound on the asynchrony.  Also shows that cohesive convergence is impossible in ASYNC for hull-diminishing or coherent algorithms when perception has errors.
-- Not stated (reviewed result, hub task 189, coordinator ruling of 19 Nov 2026): no k-ASYNC
-- scheduler and no connected start.  [Kirkpatrick2024Separating] (arXiv 2105.13042v1) §2.3.1
-- p.10: "at most k activations of one robot can occur within a single active interval of
-- another"; the result holds for every fixed k with an algorithm depending on k (p.6), so the
-- restated row quantifies over k >= 1, over the k-ASYNC model.
-- The plane engine cannot state the source's model (engine finding PE5): it has no bounded-
-- asynchrony scheduler (`Assemble/Plane/Assumptions/Model/Scheduler/`: Async, Fsync, Sequential,
-- Ssync), and the variant's assumption list omits the scheduler, which the engine reads as its
-- level-0 value, full ASYNC.  Over full ASYNC the row is [Kirkpatrick2024Separating] §8 Q2
-- (arXiv p.37), an OPEN question.  Both sources also assume a connected start ([Katreniak2011
-- Convergence] p.128 "with the initial visibility graph being connected"; [Kirkpatrick2024
-- Separating] §2.4 p.10 "starting from an arbitrary connected configuration"); the family's
-- start is `True`, and with a disconnected start (two robots at distance > V) every algorithm
-- fails.  Needs a k-ASYNC scheduler with parameter k and a connected-start condition for
-- `convergence` (planned follow-ups of hub task 189); then restate over the k-ASYNC model.

-- **Survey optimality**: the measure `colours` of the variant "Limited visibility, asynchronous" is tight.  No colours.
-- Not stated (reviewed optimality, hub task 189, coordinator ruling of 19 Nov 2026): its upper
-- half is the withdrawn results 0 and 1 of this variant (0 colours under k-ASYNC); over the
-- engine's full ASYNC it would state [Kirkpatrick2024Separating] §8 Q2 as solved.
-- The plane engine cannot state the source's model (engine finding PE5): it has no bounded-
-- asynchrony scheduler (`Assemble/Plane/Assumptions/Model/Scheduler/`: Async, Fsync, Sequential,
-- Ssync), and the variant's assumption list omits the scheduler, which the engine reads as its
-- level-0 value, full ASYNC.  Over full ASYNC the row is [Kirkpatrick2024Separating] §8 Q2
-- (arXiv p.37), an OPEN question.  Both sources also assume a connected start ([Katreniak2011
-- Convergence] p.128 "with the initial visibility graph being connected"; [Kirkpatrick2024
-- Separating] §2.4 p.10 "starting from an arbitrary connected configuration"); the family's
-- start is `True`, and with a disconnected start (two robots at distance > V) every algorithm
-- fails.  Needs a k-ASYNC scheduler with parameter k and a connected-start condition for
-- `convergence` (planned follow-ups of hub task 189); then restate over the k-ASYNC model.

-- **Survey optimality**: the measure `time` of the variant "Limited visibility, asynchronous" is unknown.  Full ASYNC is open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is point convergence with limited visibility solvable in full ASYNC, without perception or motion errors? [Kirkpatrick2024Separating]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Is there a problem that separates k-ASYNC from SSYNC? [Kirkpatrick2024Separating]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end limited_async

end convergence

end Claims
