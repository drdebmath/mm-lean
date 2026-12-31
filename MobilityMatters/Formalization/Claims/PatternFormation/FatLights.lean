module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fat_lights` of the family `pattern-formation`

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

section fat_lights
-- Variant "Opaque fat robots with lights, ASYNC, one axis".

/-- The variant's assumptions, as the survey records them: body = fat, faults = none, frames = one-axis, memory = lights, visibility = unlimited. -/
def assumptions_fat_lights : Assumptions :=
  [("body", "fat"), ("faults", "none"), ("frames", "one-axis"), ("memory", "lights"), ("visibility", "unlimited")]

/-- **Survey result [Bose2020Fat]** (role "best"), on the variant "Opaque fat robots with lights, ASYNC, one axis", under the assumptions body = fat, faults = none, frames = one-axis, memory = lights, visibility = unlimited: - agents, 10 colours, memory -, time \\text{finite}.  Introductory and current best. Theorem 1: solvable if and only if the start is not symmetric about a line parallel to the agreed axis through no robot centre. $\\Theta(n)$ moves in total (Theorem 8), analysed under SSYNC with rigid moves. -/
-- The source's team restriction is part of the covered team class.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the class of [Bose2020Fat] Thm 1 (arXiv 1910.02706 p.4: "solvable if and only if the initial configuration is not symmetric with respect to a line K which 1) is parallel to the agreed axis and 2) does not pass through the center of any robot"), `fun w => ¬ MobilityMatters.Assemble.Plane.Symmetry.MirrorPairedStart w.1.2`: the start is not specular about a robot-free line parallel to the agreed (North) axis; sufficiency half only, the necessity half is [Bose2021Opaque] Thm 2 (hub task 306).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Bose2020Fat_fat_lights_0 (M : Model) (hassumptions : M.assumptions = assumptions_fat_lights) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 10)) (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `colours` of the variant "Opaque fat robots with lights, ASYNC, one axis" is unknown.  The minimum is open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Opaque fat robots with lights, ASYNC, one axis" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end fat_lights

end pattern_formation

end Claims
