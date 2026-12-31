module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `opaque_lights` of the family `pattern-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/PatternFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace pattern_formation
-- The survey's problem `pattern-formation`: Pattern formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section opaque_lights
-- Variant "Opaque robots with lights, ASYNC, one axis, rigid".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = one-axis, memory = lights, movement = rigid, visibility = unlimited. -/
def assumptions_opaque_lights : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "one-axis"), ("memory", "lights"), ("movement", "rigid"), ("visibility", "unlimited")]

/-- **Survey result [Bose2021Opaque]** (role "best"), on the variant "Opaque robots with lights, ASYNC, one axis, rigid", under the assumptions body = point, faults = none, frames = one-axis, memory = lights, movement = rigid, visibility = unlimited: - agents, 6 colours, memory -, time \\text{finite}.  Introductory and current best. Formation fails from starts symmetric about a robot-free line parallel to the agreed axis. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the class of [Bose2021Opaque] Thm 7 (§6, arXiv v4 p.25: "solvable if and only if the initial configuration is not symmetric with respect to a line K such that 1) K is parallel to the agreed axis and 2) K is not passing through any robot. Six colors are sufficient"), `fun w => ¬ MobilityMatters.Assemble.Plane.Symmetry.MirrorPairedStart w.1.2`: the start is not specular about a robot-free line parallel to the agreed (North) axis; sufficiency half only, the necessity half is Thm 2 (hub task 307).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Bose2021Opaque_opaque_lights_0 (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.atMost (fun _ => 6)) (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `colours` of the variant "Opaque robots with lights, ASYNC, one axis, rigid" is unknown.  No lower bound beyond trivial; the minimum is open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Opaque robots with lights, ASYNC, one axis, rigid" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: The minimum number of colours, and formation with chirality only or with no agreement [Bose2021Opaque].
-- Not stated (hub task 307, coordinator ruling of 25 Nov 2026).  [Bose2021Opaque] §7 p.25:
-- "the minimum number of colors" and "The next step could be to consider robots with only
-- chirality".  Its reading `∃ c, ColourComplexityIsT M c Bound.finite` was refutable, not
-- open: the ClaimT conjunct is false for every c, because some admitted start (specular about
-- a robot-free line parallel to the agreed axis) is unsolvable (Thm 2).  The second half concerns
-- other frame models (chirality only, no agreement) and is not expressible over this model.

end opaque_lights

end pattern_formation

end Claims
