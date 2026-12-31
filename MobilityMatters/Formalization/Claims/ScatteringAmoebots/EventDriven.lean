module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `event_driven` of the family `scattering-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ScatteringAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace scattering_amoebots
-- The survey's problem `scattering-amoebots`: Scattering of particles
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section event_driven
-- Variant "SILBOT with event-driven activation".

/-- The variant's assumptions, as the survey records them: activation = event-driven, memory = oblivious, scheduler = weak. -/
def assumptions_event_driven : Assumptions :=
  [("activation", "event-driven"), ("memory", "oblivious"), ("scheduler", "weak")]

/-- **Survey result [Navarra2025Scattering]** (role "best"), on the variant "SILBOT with event-driven activation", under the assumptions activation = event-driven, memory = oblivious, scheduler = weak: - agents, memory -, time \\text{finite}.  Conditions the survey records for this result: 1-hop view; no obstacles.  Introductory and current best (Theorem 6, Corollary 2): the rule of the primer, from any configuration of contracted particles, connected or not; particles share no direction and no chirality. No bound on rounds or moves. -/
def obligation_Navarra2025Scattering_event_driven_0 (M : Model) (hassumptions : M.assumptions = assumptions_event_driven) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `moves` of the variant "SILBOT with event-driven activation" is unknown.  No move bound is given; each particle moves away from the centre of the enclosing hexagon at most $n-1$ times (Lemma 4).
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "SILBOT with event-driven activation" is unknown.  Finite; no round bound and no lower bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Bound the rounds and moves of scattering under event-driven activation [Navarra2025Scattering].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Scattering with obstacles: unsolvable deterministically with a 1-hop view even under a synchronous scheduler (Theorem 7 of [Navarra2025Scattering]); which extra capability (chirality, a 2-hop view, randomised choices) makes it solvable?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end event_driven

end scattering_amoebots

end Claims
