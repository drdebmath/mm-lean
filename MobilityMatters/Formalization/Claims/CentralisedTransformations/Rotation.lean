module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `rotation` of the family `centralised-transformations`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CentralisedTransformations.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace centralised_transformations
-- The survey's problem `centralised-transformations`: Centralised transformations of modular robots
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section rotation
-- Variant "Rotation only".

/-- The variant's assumptions, as the survey records them: mechanism = rotation. -/
def assumptions_rotation : Assumptions :=
  [("mechanism", "rotation")]

-- **Survey result [Michail2019Transformation]** (role "best"), on the variant "Rotation only", under the assumptions mechanism = rotation: - agents, memory -, moves \\text{decidable in P}.  Introductory and current best: transformability with rotations, allowing disconnection, is decidable in polynomial time (Theorem 9); preserving connectivity it is in PSPACE (Theorem 10).
-- Not stated (reviewed result, hub task 178, ruling of 20 Nov 2026 item 6): the source's
-- claim is the complexity of a decision problem.  [Michail2019Transformation] Thm 9 (p.18):
-- "Rotation-Transformability belongs to P"; Thm 10 (p.19): "RotC-Transformability is in
-- PSPACE".  A `ClaimT` row would say that one algorithm transforms every admitted instance
-- by rotations, which is false (the colour obstruction, Prop. 3 / `goalRotation_not_trivial_colour`,
-- and shapes with no rotation at all, proof of Thm 9).  The engine has no notion of deciding
-- transformability; the survey's moves field 'decidable in P' goes to the survey-data batch.

-- **Survey optimality**: the measure `moves` of the variant "Rotation only" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Rotation only" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: What is the complexity of connectivity-preserving transformability with rotations alone? The paper leaves it open (Section 7) [Michail2019Transformation].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end rotation

end centralised_transformations

end Claims
