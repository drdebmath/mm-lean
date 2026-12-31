module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_fsta_async` of the family `gathering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Gathering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering
-- The survey's problem `gathering`: Gathering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section two_fsta_async
-- Variant "Rendezvous, internal light (FSTA), ASYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = fsta, opacity = transparent, team = two, visibility = unlimited. -/
def assumptions_two_fsta_async : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "fsta"), ("opacity", "transparent"), ("team", "two"), ("visibility", "unlimited")]

/-- **Survey lower bound [Otaka2026TwoState]** on the measure `colours`: at least 3.  Bottleneck: memory.   -/
-- The precondition: SSYNC bound (Theorem 1), hence also in ASYNC.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant.
-- The survey's record: bound "3"; preconditions "SSYNC bound (Theorem 1), hence also in ASYNC".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Otaka2026TwoState_two_fsta_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_fsta_async) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `colours` of the variant "Rendezvous, internal light (FSTA), ASYNC" is unknown.  Open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Rendezvous, internal light (FSTA), ASYNC" is unknown.  Open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Can robots with internal lights solve rendezvous in ASYNC [Flocchini2016Constant] [Masuzawa2026Disorientation]? -/
-- Reviewed (hub task 262, `OPEN_STATED` of `scripts/formalize.py`): the question asks
-- whether two FSTA robots solve rendezvous in ASYNC ([Flocchini2016Constant] §6 p. 16;
-- [Masuzawa2026Disorientation] Table 2, VD+FUD, ASYNC FSTA "3-?"): some program with
-- finitely many colours gathers from every admitted start.  The model is VD+FUD with
-- non-rigid moves (δ unknown) and per-round frames, so the Lean question is at least as
-- hard as the sources' (a refutation here would not answer the sources' question); the
-- SSYNC lower bound of 3 colours is the row above.
def open_two_fsta_async_gathering_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_fsta_async) : Prop :=
  ClaimT M Bound.finite Bound.finite Bound.finite Bound.finite

end two_fsta_async

end gathering

end Claims
