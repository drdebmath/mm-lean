module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `silbot` of the family `scattering-amoebots`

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

section silbot
-- Variant "SILBOT".

/-- The variant's assumptions, as the survey records them: memory = oblivious, scheduler = weak. -/
def assumptions_silbot : Assumptions :=
  [("memory", "oblivious"), ("scheduler", "weak")]

/-- **Survey lower bound [Navarra2025Scattering]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.  Lifted by event-driven activation (Theorem 6). -/
-- The precondition: Theorem 4: deterministic, 1-hop view, no common direction and no chirality.
-- The precondition: a particle with no neighbour must never move.
-- The precondition: three particles in a row: whatever a particle with one neighbour does, a fair asynchronous adversary makes the middle particle move back and forth forever.
-- The precondition: open with the 2-hop view of SILBOT.
-- The survey records this impossibility for a class of instances that the axes
-- of the variant do not fix: "three particles in a row: whatever a particle with one neighbour does, a fair asynchronous adversary makes the middle particle move back and forth forever".
-- It is stated on that class (`QuestionOn`, from the table `QUESTION_ON` of
-- `scripts/formalize.py`): among the algorithms that admit an instance of the
-- class, none meets the goal in every instance of the class it admits.  The
-- plain `Question` does not state it: the team of one is always scattered; the precondition "1-hop view" is a precondition on the view, not on the instances, and the model must carry it (the survey: "open with the 2-hop view of SILBOT").
-- A proof counts only with a witness that the class is inhabited
-- (`QuestionOn.Inhabited`) and that the model is not degenerate (see `QuestionOn`).
-- The team class is the exact team of the source, in the agent slot.
def obligation_lb_Navarra2025Scattering_silbot_0 (M : Model) (hassumptions : M.assumptions = assumptions_silbot) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 3) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `moves` of the variant "SILBOT" is unknown.  No algorithm in this setting.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "SILBOT" is impossible.  Impossible with a 1-hop view (Theorem 4); open with the 2-hop view of SILBOT. Event-driven activation makes it solvable. -/
-- The survey records this impossibility for a class of instances that the axes
-- of the variant do not fix: the lower bound of the variant [Navarra2025Scattering]: "three particles in a row: whatever a particle with one neighbour does, a fair asynchronous adversary makes the middle particle move back and forth forever".
-- It is stated on that class (`QuestionOn`, from the table `QUESTION_ON` of
-- `scripts/formalize.py`): among the algorithms that admit an instance of the
-- class, none meets the goal in every instance of the class it admits.  The
-- plain `Question` does not state it: the team of one is always scattered; the optimality reads "Impossible with a 1-hop view (Theorem 4); open with the 2-hop view of SILBOT", so the model must carry the 1-hop view.
-- A proof counts only with a witness that the class is inhabited
-- (`QuestionOn.Inhabited`) and that the model is not degenerate (see `QuestionOn`).
-- The team class is the exact team of the source, in the agent slot.
def obligation_optimal_time_silbot (M : Model) (hassumptions : M.assumptions = assumptions_silbot) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 3) Bound.finite Bound.finite Bound.finite

-- **Open question of the survey**: Is scattering solvable in SILBOT with its original 2-hop view under adversarial activation? [Navarra2025Scattering] leave it open.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end silbot

end scattering_amoebots

end Claims
