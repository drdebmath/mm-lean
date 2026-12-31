module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `limited_compass` of the family `gathering`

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

section limited_compass
-- Variant "Limited visibility with a compass, ASYNC".
-- Audit #260 (coordinator ruling of 22 Nov 2026, (2)): the model of this variant admits only
-- connected starts (`connectedGatheringStart := true`, radius V = 1), the condition of
-- [Flocchini2005Limited] Thm 4.2 (PDF p.20).  The lower-bound row
-- `obligation_lb_Flocchini2005Limited_limited_compass_0` is the survey's "not a bound on the
-- variant itself" (Lemma 4.7, PDF pp.12-13: a disconnected start).  It is discharged over the
-- sibling model `Proofs.model_disconnected_compass` (`connectedGatheringStart := false`, the same
-- assumption list), by `Proofs.obligation_lb_Flocchini2005Limited_limited_compass_0_disconnected`,
-- never over `model_limited_compass`: there it is the negation of the result row
-- `obligation_Flocchini2005Limited_limited_compass_0` (ClaimT with 0 colours), so both cannot hold
-- on the variant's own model.

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = compass, opacity = transparent. -/
def assumptions_limited_compass : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "compass"), ("opacity", "transparent")]

/-- **Survey result [Flocchini2005Limited]** (role "best"), on the variant "Limited visibility with a compass, ASYNC", under the assumptions body = point, faults = none, frames = compass, opacity = transparent: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: initial distance graph (edges between robots at distance at most $V$) connected; no multiplicity detection; agreement on the directions and orientations of both axes, not on unit or origin.  Introductory and current best (Theorem 4.2): all robots gather at a point on the rightmost initial vertical axis. Non-rigid moves with a minimum distance $\\delta$. -/
def obligation_Flocchini2005Limited_limited_compass_0 (M : Model) (hassumptions : M.assumptions = assumptions_limited_compass) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Flocchini2005Limited]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.  Not a bound on the variant itself: it shows that connectivity of the initial distance graph is necessary. -/
-- The precondition: if the initial distance graph is disconnected (Lemma 4.7).
-- The precondition: two robots at distance more than $V$ under a fully synchronous scheduler see the same empty view and keep their distance.
-- The precondition: holds for any deterministic algorithm, with a compass.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Flocchini2005Limited_limited_compass_0 (M : Model) (hassumptions : M.assumptions = assumptions_limited_compass) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Limited visibility with a compass, ASYNC" is tight.  No colours. -/
def obligation_optimal_colours_limited_compass (M : Model) (hassumptions : M.assumptions = assumptions_limited_compass) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Limited visibility with a compass, ASYNC" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end limited_compass

end gathering

end Claims
