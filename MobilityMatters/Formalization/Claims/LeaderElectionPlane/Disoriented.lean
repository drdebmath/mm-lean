module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disoriented` of the family `leader-election-plane`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/LeaderElectionPlane.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace leader_election_plane
-- The survey's problem `leader-election-plane`: Leader election in the plane
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section disoriented
-- Variant "Disoriented robots, with or without chirality".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, visibility = unlimited. -/
def assumptions_disoriented : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("visibility", "unlimited")]

-- **Survey result [Dieudonne2013Geoleader]** (role "best"), on the variant "Disoriented robots, with or without chirality", under the assumptions body = point, faults = none, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Complete characterisation for every $n > 1$, with and without chirality. Introduced at OPODIS 2007 by Dieudonné and Petit.
-- Not stated (hub task 277, ruling of 19 Nov 2026, R1): [Dieudonne2013Geoleader] is a
-- characterisation, not an all-instance result.  Without chirality (frames = none, the variant's
-- axis) Thm 4.15 (p.14) elects exactly on the configurations it lists; with chirality Lemmas
-- 3.11/3.12 (pp.8-9) and Thm 3.13 (p.10), unified in Thm 4.17 (p.14).  The generic `Claim` (one
-- algorithm elects on every admitted instance) contradicts the variant's own lower-bound row
-- `obligation_lb_Dieudonne2013Geoleader_disoriented_0` (the remark after Thm 3.13, p.10: "when
-- n = 2, it is impossible to elect a unique leader in a deterministic way").  The sensors are
-- static (sect. 2.1 p.4), so "time finite" is vacuous.  The variant has no model (E1).  Restate
-- with an instance class of the electable configurations of Thm 4.15 once the model and the
-- SEC/Lyndon layer exist (`Survey/LeaderElectionPlane/Goal.lean`, PENDING).

/-- **Survey lower bound [Dieudonne2013Geoleader]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.   -/
-- The precondition: $n = 2$.
-- The precondition: symmetric configurations.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, (M.size w = 2) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: `M.size` counts the distinct points of the start (`Assemble/Plane.lean`), while the survey's `n = 2` is two robots: three robots on two points include starts that are not symmetric; the impossibility is stated on the class of the teams of two.
-- The survey's record: bound "\\text{impossible}"; preconditions "$n = 2$"; "symmetric configurations".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Dieudonne2013Geoleader_disoriented_0 (M : Model) (hassumptions : M.assumptions = assumptions_disoriented) : Prop :=
  QuestionOn M (fun w => M.team w = 2) Bound.finite Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `colours` of the variant "Disoriented robots, with or without chirality" is tight.  No colours.
-- Not stated (hub task 277, ruling of 19 Nov 2026, R3): 0 colours is the OBLOT assumption of the
-- family (`Survey.LeaderElectionPlane.colours_oblivious`), not an optimality result; the upper half
-- of ColourComplexityIs M 0 needs an algorithm that elects on every admitted instance, which the
-- variant's lower-bound row refutes on teams of two ([Dieudonne2013Geoleader], remark after
-- Thm 3.13, p.10).  The variant has no model (E1).

-- **Survey optimality**: the measure `time` of the variant "Disoriented robots, with or without chirality" is unknown.  Leader election here is a static decision.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end disoriented

end leader_election_plane

end Claims
