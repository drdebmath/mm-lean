module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `universal` of the family `coating-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CoatingAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace coating_amoebots
-- The survey's problem `coating-amoebots`: Coating
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section universal
-- Variant "Universal coating".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, memory = constant, orientation = chirality, scheduler = strong. -/
def assumptions_universal : Assumptions :=
  [("algorithm", "randomized"), ("memory", "constant"), ("orientation", "chirality"), ("scheduler", "strong")]

-- **Survey result [Derakhshandeh2017Coating]** (role "introductory"), on the variant "Universal coating", under the assumptions algorithm = randomized, memory = constant, orientation = chirality, scheduler = strong: - agents, memory -, moves O(n^2).  Worst-case work-optimal: $\\Theta(n^2)$ moves (Theorem 2).
-- Not stated (reviewed result, hub task 132): the engine cannot state the source's claim.
-- [Derakhshandeh2017Coating] Thm 2 (p.28): worst-case optimal work Theta(n^2), work = number of
-- movements (p.4); the leader election is the randomised one of Derakhshandeh2015 (p.16).
-- The Matter engine cannot state it: the object is read only by the goal, particles neither see it
-- nor are kept out of it (engine finding E7), a particle reads no neighbour memory (E1), port
-- labels are re-chosen every round (E2), and the family goal's input is `True`, so an empty,
-- infinite or particle-overlapping object is admitted (contract D1).
-- Over the generated model the ClaimT is false: one contracted particle with the empty object is
-- admitted and no run coats the empty object (scratch proof `T132.universal_row1_false`,
-- ownscratch/t132/Refute.lean, re-checked 23 Nov 2026 at HEAD); with a nonempty-object input it
-- stays false by object blindness (E7, `T190.object_blind`).
-- Restate after the engine follow-ups (object-aware view and blocking, task 144; neighbour memory
-- E1; fixed orientations E2) with the input `Survey.CoatingAmoebots.ValidUniversal` and the goal
-- `Survey.CoatingAmoebots.GoalUniversalStable` (Goal.lean, hub task 132). The measure is moves
-- (`Model.onMoves`, task 113).

-- **Survey result [Daymude2018Coating]** (role "best"), on the variant "Universal coating", under the assumptions algorithm = randomized, memory = constant, orientation = chirality, scheduler = strong: - agents, memory -, time O(n).  With high probability; randomisation enters only through the leader election.
-- Not stated (reviewed result, hub task 132): the engine cannot state the source's claim.
-- [Daymude2018Coating] Thm 2 (p.22): O(n) asynchronous rounds w.h.p. (footnote 7: runtime w.h.p.,
-- correctness guaranteed); the randomness is that of the leader election (sect. 4.3, Lemma 8
-- p.20).  The engine is deterministic (`algorithm = randomized` is a label only), so the w.h.p.
-- bound has no reading (engine finding: stochastic results).
-- The Matter engine cannot state it: the object is read only by the goal, particles neither see it
-- nor are kept out of it (engine finding E7), a particle reads no neighbour memory (E1), port
-- labels are re-chosen every round (E2), and the family goal's input is `True`, so an empty,
-- infinite or particle-overlapping object is admitted (contract D1).
-- Over the generated model the ClaimT is false: one contracted particle with the empty object is
-- admitted and no run coats the empty object (scratch proof `T132.universal_row2_false`,
-- ownscratch/t132/Refute.lean, re-checked 23 Nov 2026 at HEAD); with a nonempty-object input it
-- stays false by object blindness (E7, `T190.object_blind`).
-- Needs a randomised engine in addition to the follow-ups below.  Restate after the engine
-- follow-ups (object-aware view and blocking, task 144; neighbour memory E1; fixed orientations
-- E2) with the input `Survey.CoatingAmoebots.ValidUniversal` and the goal
-- `Survey.CoatingAmoebots.GoalUniversalStable` (Goal.lean, hub task 132).

-- **Survey lower bound [Daymude2018Coating]** on the measure `time`: at least \\Omega(n).  Bottleneck: locality.  
-- Not stated (reviewed result, hub task 132): the engine cannot state the source's claim.
-- [Daymude2018Coating] Lemma 1 (p.11): Omega(n) rounds in the deterministic worst case (a line
-- attached to the object by one particle).
-- The Matter engine cannot state it: the object is read only by the goal, particles neither see it
-- nor are kept out of it (engine finding E7), a particle reads no neighbour memory (E1), port
-- labels are re-chosen every round (E2), and the family goal's input is `True`, so an empty,
-- infinite or particle-overlapping object is admitted (contract D1).
-- Over the generated model the lower bound is vacuously true, since no algorithm solves every
-- admitted instance (scratch `T132.universal_row3_vacuous`, ownscratch/t132/Refute.lean), so
-- stating it would give a vacuous PROVED.
-- Restate after the engine follow-ups (object-aware view and blocking, task 144; neighbour memory
-- E1; fixed orientations E2) with the input `Survey.CoatingAmoebots.ValidUniversal` and the goal
-- `Survey.CoatingAmoebots.GoalUniversalStable` (Goal.lean, hub task 132).

-- **Survey lower bound [Derakhshandeh2017Coating]** on the measure `moves`: at least \\Omega(n^2).  Bottleneck: distance.  
-- Not stated (reviewed result, hub task 132): the engine cannot state the source's claim.
-- [Derakhshandeh2017Coating] Lemma 15 (p.28): Omega(n^2) work for any algorithm; work = number of
-- movements (p.4), not rounds.
-- The Matter engine cannot state it: the object is read only by the goal, particles neither see it
-- nor are kept out of it (engine finding E7), a particle reads no neighbour memory (E1), port
-- labels are re-chosen every round (E2), and the family goal's input is `True`, so an empty,
-- infinite or particle-overlapping object is admitted (contract D1).
-- Over the generated model the lower bound is vacuously true, since no algorithm solves every
-- admitted instance (scratch `T132.universal_row4_vacuous`, ownscratch/t132/Refute.lean), so
-- stating it would give a vacuous PROVED.
-- Restate after the engine follow-ups (object-aware view and blocking, task 144; neighbour memory
-- E1; fixed orientations E2) with the input `Survey.CoatingAmoebots.ValidUniversal` and the goal
-- `Survey.CoatingAmoebots.GoalUniversalStable` (Goal.lean, hub task 132). The measure is moves
-- (`Model.onMoves`, task 113).

-- **Survey optimality**: the measure `moves` of the variant "Universal coating" is tight.  $\\Theta(n^2)$ moves.
-- Not stated (reviewed result, hub task 132): the engine cannot state the source's claim.
-- [Derakhshandeh2017Coating] Thm 2 and Lemma 15 (p.28): Theta(n^2) work.  Its halves are the
-- withdrawn result 0 and lower bound 1 of this variant.
-- The Matter engine cannot state it: the object is read only by the goal, particles neither see it
-- nor are kept out of it (engine finding E7), a particle reads no neighbour memory (E1), port
-- labels are re-chosen every round (E2), and the family goal's input is `True`, so an empty,
-- infinite or particle-overlapping object is admitted (contract D1).
-- Over the generated model the ClaimT is false: one contracted particle with the empty object is
-- admitted and no run coats the empty object (scratch proof `T132.universal_row5_false`,
-- ownscratch/t132/Refute.lean, re-checked 23 Nov 2026 at HEAD); with a nonempty-object input it
-- stays false by object blindness (E7, `T190.object_blind`).
-- Restate after the engine follow-ups (object-aware view and blocking, task 144; neighbour memory
-- E1; fixed orientations E2) with the input `Survey.CoatingAmoebots.ValidUniversal` and the goal
-- `Survey.CoatingAmoebots.GoalUniversalStable` (Goal.lean, hub task 132).

-- **Survey optimality**: the measure `time` of the variant "Universal coating" is tight.  $\\Theta(n)$ rounds.
-- Not stated (reviewed result, hub task 132): the engine cannot state the source's claim.
-- [Daymude2018Coating] Thm 2 (p.22, w.h.p.) and Lemma 1 (p.11): Theta(n) rounds.  Its halves are
-- the withdrawn result 1 (w.h.p., no randomised engine) and lower bound 0 of this variant.
-- The Matter engine cannot state it: the object is read only by the goal, particles neither see it
-- nor are kept out of it (engine finding E7), a particle reads no neighbour memory (E1), port
-- labels are re-chosen every round (E2), and the family goal's input is `True`, so an empty,
-- infinite or particle-overlapping object is admitted (contract D1).
-- Over the generated model the ClaimT is false: one contracted particle with the empty object is
-- admitted and no run coats the empty object (scratch proof `T132.universal_row6_false`,
-- ownscratch/t132/Refute.lean, re-checked 23 Nov 2026 at HEAD); with a nonempty-object input it
-- stays false by object blindness (E7, `T190.object_blind`).
-- Restate after the engine follow-ups (object-aware view and blocking, task 144; neighbour memory
-- E1; fixed orientations E2) with the input `Survey.CoatingAmoebots.ValidUniversal` and the goal
-- `Survey.CoatingAmoebots.GoalUniversalStable` (Goal.lean, hub task 132).

end universal

end coating_amoebots

end Claims
