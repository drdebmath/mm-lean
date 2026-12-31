module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_fcom_rigid` of the family `gathering`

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

section two_fcom_rigid
-- Variant "Rendezvous, external light (FCOM), ASYNC, rigid".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = fcom, movement = rigid, opacity = transparent, team = two, visibility = unlimited. -/
def assumptions_two_fcom_rigid : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "fcom"), ("movement", "rigid"), ("opacity", "transparent"), ("team", "two"), ("visibility", "unlimited")]

/-- **Survey result [Flocchini2016Constant]** (role "introductory"), on the variant "Rendezvous, external light (FCOM), ASYNC, rigid", under the assumptions body = point, faults = none, memory = fcom, movement = rigid, opacity = transparent, team = two, visibility = unlimited: - agents, 12 colours, memory -, time \\text{finite}.  Theorem 15, from a preset colour; each robot uses its own unit of distance. -/
def obligation_Flocchini2016Constant_two_fcom_rigid_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_fcom_rigid) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 12)) (Bound.finite) (Bound.finite)

/-- **Survey result [Masuzawa2026Disorientation]** (role "best"), on the variant "Rendezvous, external light (FCOM), ASYNC, rigid", under the assumptions body = point, faults = none, memory = fcom, movement = rigid, opacity = transparent, team = two, visibility = unlimited: - agents, 6 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: each robot keeps a fixed unit of distance, while its rotation and reflection may change at every Look.  Theorem 10, from a designated colour. A preprint, not peer reviewed. -/
def obligation_Masuzawa2026Disorientation_two_fcom_rigid_1 (M : Model) (hassumptions : M.assumptions = assumptions_two_fcom_rigid) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 6)) (Bound.finite) (Bound.finite)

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
def obligation_lb_Otaka2026TwoState_two_fcom_rigid_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_fcom_rigid) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Rendezvous, external light (FCOM), ASYNC, rigid" is tight.  $\\Theta(1)$ colours; the exact number is between 3 and 6. -/
-- The survey records an interval, not a number: 6 colours suffice and 2 do not; whether 3, 4 or
-- 5 suffice is open (the open question of the variant).  Upper half: [Masuzawa2026Disorientation],
-- Theorem 10, p. 14 (two FCOM robots, ASYNC, rigid, 6 colours, from the designated colour).
-- Lower half: [Otaka2026TwoState], Theorem 1, p. 7 (two colours do not suffice in SSYNC, FCOM or
-- FSTA, for any n ≥ 2), uniform over the starts of the variant.
-- The statement is the conjunction of: `obligation_Masuzawa2026Disorientation_two_fcom_rigid_1`, `obligation_lb_Otaka2026TwoState_two_fcom_rigid_0`.
def obligation_optimal_colours_two_fcom_rigid (M : Model) (hassumptions : M.assumptions = assumptions_two_fcom_rigid) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 6)) (Bound.finite) (Bound.finite) ∧ QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Rendezvous, external light (FCOM), ASYNC, rigid" is unknown.  Time is not analysed; only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between 3 and 6 colours [Masuzawa2026Disorientation].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end two_fcom_rigid

end gathering

end Claims
