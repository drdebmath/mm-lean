module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_lights_mobility` of the family `gathering`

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

section two_lights_mobility
-- Variant "Rendezvous, full lights, a mobility fault, ASYNC".
-- MODEL: hand-written and accepted (hub task 7286), bound by `HAND_WRITTEN_BINDINGS` since 26 Dec 2026.
-- `Survey/Gathering/TwoLightsMobilityModel.lean`: mobility faults (a faulty robot never moves again but
-- keeps Look, Compute and its light), at most one of the two robots, the indulgent goal of
-- [Pramanick2025Mobility] Definition 1, ASYNC, rigid moves.  The frames are re-chosen at every
-- activation, so the lower bound (Theorem 2) is weaker than with one fixed frame per robot.

/-- The variant's assumptions, as the survey records them: body = point, faults = mobility, memory = lights, movement = rigid, opacity = transparent, team = two, visibility = unlimited. -/
def assumptions_two_lights_mobility : Assumptions :=
  [("body", "point"), ("faults", "mobility"), ("memory", "lights"), ("movement", "rigid"), ("opacity", "transparent"), ("team", "two"), ("visibility", "unlimited")]

/-- **Survey result [Pramanick2025Mobility]** (role "best"), on the variant "Rendezvous, full lights, a mobility fault, ASYNC", under the assumptions body = point, faults = mobility, memory = lights, movement = rigid, opacity = transparent, team = two, visibility = unlimited: - agents, 3 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: every move of a correct robot reaches its destination (implicit in the paper).  Introductory and current best (Theorem 3); $O(1)$ epochs when no robot is faulty. A preprint, not peer reviewed. -/
def obligation_Pramanick2025Mobility_two_lights_mobility_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_lights_mobility) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Pramanick2025Mobility]** on the measure `colours`: at least 3.  Bottleneck: memory.   -/
-- The precondition: Theorem 2: 2 colours are impossible in ASYNC.
-- The precondition: the adversary gives robots of the same colour local coordinate systems that mirror each other across the perpendicular bisector of the two robots, so the proof needs robots without a common compass or chirality.
-- The precondition: indulgent goal: meet at the faulty robot's position.
-- Uniform lower bound: no program with at most 2 colours solves every
-- admitted instance of the source's team class; the per-instance `Needs`
-- of the generator is not the survey's claim (reviewed, 18 Nov 2026).
def obligation_lb_Pramanick2025Mobility_two_lights_mobility_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_lights_mobility) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Rendezvous, full lights, a mobility fault, ASYNC" is tight.  Exactly 3 colours. -/
def obligation_optimal_colours_two_lights_mobility (M : Model) (hassumptions : M.assumptions = assumptions_two_lights_mobility) : Prop :=
  ColourComplexityIsT M 3 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Rendezvous, full lights, a mobility fault, ASYNC" is unknown.  No time bound is given when a fault occurs.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end two_lights_mobility

end gathering

end Claims
