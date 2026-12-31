module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `defected_fsync_non_rigid` of the family `gathering`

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

section defected_fsync_non_rigid
-- Variant "Defected view over points, FSYNC, non-rigid".
-- NO MODEL (survey batch of 21 Nov 2026, hub task 629): the plane engine's Look shows
-- every robot in sight (`sightPositions`, `view = full`); the adversarial defected view, in which
-- only K robots are seen, is not modelled, so `scripts/generate_models.py` gives this
-- variant no model.  The rows below are stated over an arbitrary `M` (STATED ONLY, no
-- model); K is not a parameter of any model ([Shukla2026Gathering]).

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = none, memory = oblivious, movement = non-rigid, multiplicity = none, opacity = transparent, scheduler = fsync, team = three-plus, view = points-defected, visibility = unlimited. -/
def assumptions_defected_fsync_non_rigid : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "none"), ("memory", "oblivious"), ("movement", "non-rigid"), ("multiplicity", "none"), ("opacity", "transparent"), ("scheduler", "fsync"), ("team", "three-plus"), ("view", "points-defected"), ("visibility", "unlimited")]

/-- **Survey result [Shukla2026Gathering]** (role "best"), on the variant "Defected view over points, FSYNC, non-rigid", under the assumptions body = point, faults = none, frames = none, memory = oblivious, movement = non-rigid, multiplicity = none, opacity = transparent, scheduler = fsync, team = three-plus, view = points-defected, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n = 4$ and $K = 2$; non-rigid moves of at least $\\delta$.  Introductory and current best (Theorem 4.1: \"Algorithm 1 gathers all synchronized robots in finite time under the adversarial (4, 2)-defected view model\"). A robot that sees one other point moves to the midpoint. A robot that sees two other points moves to the centroid of an equilateral triangle, to the midpoint of the base of an isosceles one (but waits if it is the apex and the apex angle is $120^\\circ$), to the midpoint of the longest side of any other triangle, and, on a line, to the midpoint of the outer points or of itself and the farther point. Unlike the algorithm of [Kim2023Gathering] for the distance-based view, the destination depends on where the observer is in the triangle, which Kim et al. state is necessary in the adversarial view. -/
-- The source's team restriction is part of the covered team class.
def obligation_Shukla2026Gathering_defected_fsync_non_rigid_0 (M : Model) (hassumptions : M.assumptions = assumptions_defected_fsync_non_rigid) : Prop :=
  ClaimT M (Bound.exact 4) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Defected view over points, FSYNC, non-rigid" is tight.  No colours. -/
-- The source's team restriction is part of the covered team class.
def obligation_optimal_colours_defected_fsync_non_rigid (M : Model) (hassumptions : M.assumptions = assumptions_defected_fsync_non_rigid) : Prop :=
  ColourComplexityIsT M 0 (Bound.exact 4)

-- **Survey optimality**: the measure `time` of the variant "Defected view over points, FSYNC, non-rigid" is unknown.  Finite time only; no bound on rounds is proved. Impossible for $n = 3$, $K = 1$ (setting *Distance-based defected view, FSYNC*).
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: How many FSYNC rounds do four robots need in the $(4,2)$ defected view over points? [Kim2023Gathering] need at most four rounds in the distance-based view and three rounds for $n \\ge 5$, $K = n-2$; [Shukla2026Gathering] prove only finite time.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end defected_fsync_non_rigid

end gathering

end Claims
