module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `silbot` of the family `coating-amoebots`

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

section silbot
-- Variant "SILBOT, chirality, deterministic".

/-- The variant's assumptions, as the survey records them: memory = oblivious, orientation = chirality, scheduler = weak. -/
def assumptions_silbot : Assumptions :=
  [("memory", "oblivious"), ("orientation", "chirality"), ("scheduler", "weak")]

-- **Survey result [Navarra2023Coating]** (role "best"), on the variant "SILBOT, chirality, deterministic", under the assumptions memory = oblivious, orientation = chirality, scheduler = weak: - agents, memory -, time O(n^2).  Conditions the survey records for this result: 2-hop view; exterior awareness: a particle can tell a hole from the outside.  Introductory and current best.
-- Not stated (reviewed result, hub task 132): the engine cannot state the source's claim.
-- [Navarra2023Coating] Thm 4 (p.14): algorithm chc solves chcp (Def. 2 p.7) in Theta(n^2) rounds,
-- with a 2-hop view, exterior awareness (p.4-5) and a convex object.
-- The Matter engine cannot state it: the view is one hop and occupancy only, without the object,
-- the 2-hop view or exterior awareness (E7; contract D11), an oblivious program may contract back
-- into its tail while SILBOT expansions are irrevocable and contractions automatic (D12), and the
-- family goal's input is `True`, so an empty object is admitted (contract D1).
-- Over the generated model the ClaimT is false: one contracted particle with the empty object is
-- admitted and no run coats the empty object (scratch proof `T132.silbot_row7_false`,
-- ownscratch/t132/Refute.lean, re-checked 23 Nov 2026 at HEAD); with a nonempty-object input it
-- stays false by object blindness (E7, `T190.object_blind`).
-- Restate after the engine follow-ups (object view, 2-hop view, exterior awareness, SILBOT move
-- semantics) with the input `Survey.CoatingAmoebots.ValidSilbot` and the goal
-- `Survey.CoatingAmoebots.GoalSilbotStable` (Goal.lean, hub task 132).

-- **Survey lower bound [Navarra2023Coating]** on the measure `time`: at least \\Omega(n^2).  Bottleneck: oblivious silent particles.  
-- Not stated (reviewed result, hub task 132): the engine cannot state the source's claim.
-- [Navarra2023Coating] p.14: the problem lower bound is argued informally ("Intuitively, the
-- O(n^2) cost ... turns out to be necessary"); Thm 4 is about algorithm chc only, so there is no
-- theorem to state.
-- The Matter engine cannot state it: the view is one hop and occupancy only, without the object,
-- the 2-hop view or exterior awareness (E7; contract D11), an oblivious program may contract back
-- into its tail while SILBOT expansions are irrevocable and contractions automatic (D12), and the
-- family goal's input is `True`, so an empty object is admitted (contract D1).
-- Over the generated model the lower bound is vacuously true, since no algorithm solves every
-- admitted instance (scratch `T132.silbot_row8_vacuous`, ownscratch/t132/Refute.lean), so stating
-- it would give a vacuous PROVED.
-- Record as an informal argument; a problem lower bound needs a proof first.

-- **Survey optimality**: the measure `moves` of the variant "SILBOT, chirality, deterministic" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "SILBOT, chirality, deterministic" is tight.  $\\Theta(n^2)$ rounds; the lower bound is argued informally.
-- Not stated (reviewed result, hub task 132): the engine cannot state the source's claim.
-- [Navarra2023Coating] Thm 4 (p.14): Theta(n^2) rounds for algorithm chc; the problem lower bound
-- is informal (withdrawn lower bound 0).
-- The Matter engine cannot state it: the view is one hop and occupancy only, without the object,
-- the 2-hop view or exterior awareness (E7; contract D11), an oblivious program may contract back
-- into its tail while SILBOT expansions are irrevocable and contractions automatic (D12), and the
-- family goal's input is `True`, so an empty object is admitted (contract D1).
-- Over the generated model the ClaimT is false: one contracted particle with the empty object is
-- admitted and no run coats the empty object (scratch proof `T132.silbot_row9_false`,
-- ownscratch/t132/Refute.lean, re-checked 23 Nov 2026 at HEAD); with a nonempty-object input it
-- stays false by object blindness (E7, `T190.object_blind`).
-- Restate after the engine follow-ups (object view, 2-hop view, exterior awareness, SILBOT move
-- semantics) with the input `Survey.CoatingAmoebots.ValidSilbot` and the goal
-- `Survey.CoatingAmoebots.GoalSilbotStable` (Goal.lean, hub task 132).

-- **Open question of the survey**: Coating in SILBOT without chirality [Navarra2023Coating].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Multi-layer coating, which \"seems unfeasible\" in SILBOT [Navarra2023Coating].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end silbot

end coating_amoebots

end Claims
