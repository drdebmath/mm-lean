module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `lights_mobility_opaque` of the family `gathering`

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

section lights_mobility_opaque
-- Variant "Gathering, full lights, mobility faults, opaque, ASYNC".
-- MODEL: hand-written and accepted (hub task 7298), bound by `HAND_WRITTEN_BINDINGS` since 26 Dec 2026.
-- `Survey/Gathering/LightsMobilityOpaqueModel.lean`: mobility faults, `f < N`, opacity, the indulgent goal
-- of [Pramanick2025Mobility] Definition 1, and co-located robots that act as one entity (Section 2,
-- p. 5; Theorem 1 shows it necessary).  The frames are re-chosen at every activation.  The rows of
-- Theorems 4 and 5 are STATED ONLY; Theorem 2 is PROVED.

/-- The variant's assumptions, as the survey records them: body = point, faults = mobility, memory = lights, movement = rigid, opacity = opaque, visibility = unlimited. -/
def assumptions_lights_mobility_opaque : Assumptions :=
  [("body", "point"), ("faults", "mobility"), ("memory", "lights"), ("movement", "rigid"), ("opacity", "opaque"), ("visibility", "unlimited")]

/-- **Survey result [Pramanick2025Mobility]** (role "best"), on the variant "Gathering, full lights, mobility faults, opaque, ASYNC", under the assumptions body = point, faults = mobility, memory = lights, movement = rigid, opacity = opaque, visibility = unlimited: - agents, 26 colours, memory -, time O(\\max\\{h, f\\}).  Conditions the survey records for this result: robots on one point act as a single entity: activated together, one snapshot, one destination (necessary: Theorem 1); every move of a correct robot reaches its destination (implicit in the paper).  Theorem 5; $h$ is the number of convex layers of the initial configuration (the boundary of the convex hull of all robots, then of the robots inside it, and so on). Introductory as well: Theorem 4 is in the same paper. A preprint, not peer reviewed. -/
-- The bound(s) time O(\max\{h, f\}) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Pramanick2025Mobility_lights_mobility_opaque_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_mobility_opaque) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 26)) (Bound.finite) (Bound.finite)

/-- **Survey result [Pramanick2025Mobility]** (role "other"), on the variant "Gathering, full lights, mobility faults, opaque, ASYNC", under the assumptions body = point, faults = mobility, memory = lights, movement = rigid, opacity = opaque, visibility = unlimited: - agents, 7 colours, memory -, time O(n).  Conditions the survey records for this result: robots on one point act as a single entity (necessary: Theorem 1); every move of a correct robot reaches its destination (implicit in the paper).  Theorem 4: fewer colours, more time. A preprint, not peer reviewed. -/
def obligation_Pramanick2025Mobility_lights_mobility_opaque_1 (M : Model) (hassumptions : M.assumptions = assumptions_lights_mobility_opaque) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 7)) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey lower bound [Pramanick2025Mobility]** on the measure `colours`: at least 3.  Bottleneck: memory.   -/
-- The precondition: Theorem 2: $n = 2$ with at most one faulty robot.
-- The precondition: the adversary gives robots of the same colour mirrored local coordinate systems.
-- The precondition: indulgent goal: meet at the faulty robot's position.
-- Uniform lower bound: no program with at most 2 colours solves every
-- admitted instance of the source's team class; the per-instance `Needs`
-- of the generator is not the survey's claim (reviewed, 18 Nov 2026).
def obligation_lb_Pramanick2025Mobility_lights_mobility_opaque_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_mobility_opaque) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 2) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `colours` of the variant "Gathering, full lights, mobility faults, opaque, ASYNC" is tight.  $\\Theta(1)$: between 3 and 7 colours.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Gathering, full lights, mobility faults, opaque, ASYNC" is unknown.  No lower bound in terms of $n$, $h$ or $f$; the authors call Theorem 5 optimal when $h$ and $f$ are constants.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Lower bounds on time for indulgent gathering with mobility faults [Pramanick2025Mobility].
-- Not stated (survey batch of 18 Nov 2026).  The question asks for lower bounds on time, not
-- for one proposition: [Pramanick2025Mobility] gives no time lower bound in n, h or f.  The
-- variant has no model either: the plane engine has no mobility fault (a faulty robot that
-- stops moving but keeps its light working).

end lights_mobility_opaque

end gathering

end Claims
