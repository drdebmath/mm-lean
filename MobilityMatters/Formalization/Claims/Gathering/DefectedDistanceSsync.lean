module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `defected_distance_ssync` of the family `gathering`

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

section defected_distance_ssync
-- Variant "Distance-based defected view, SSYNC".
-- NO MODEL (survey batch of 21 Nov 2026, hub task 629): the plane engine's Look shows
-- every robot in sight (`sightPositions`, `view = full`); the distance-based defected view, in which
-- only K robots are seen, is not modelled, so `scripts/generate_models.py` gives this
-- variant no model.  The rows below are stated over an arbitrary `M` (STATED ONLY, no
-- model); K is not a parameter of any model ([Aliberti2025Defected]).

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = none, memory = oblivious, movement = rigid, multiplicity = weak, opacity = transparent, scheduler = ssync, team = three-plus, view = distance-defected, visibility = unlimited. -/
def assumptions_defected_distance_ssync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "none"), ("memory", "oblivious"), ("movement", "rigid"), ("multiplicity", "weak"), ("opacity", "transparent"), ("scheduler", "ssync"), ("team", "three-plus"), ("view", "distance-defected"), ("visibility", "unlimited")]

/-- **Survey lower bound [Aliberti2025Defected]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.   -/
-- The precondition: $n = 4$ and $K = 2$, starting at four distinct points (Theorem 2).
-- The precondition: deterministic, oblivious, no agreement on coordinates, weak multiplicity detection over the robots seen.
-- The precondition: the core is a configuration of two points with two robots each, where all robots have the same view and activating one pair repeats it or halves its distance (Theorem 1); the reduction from distinct starts (Lemmas 1 to 4) is only sketched.
-- The precondition: the paper does not say whether moves are rigid; the proofs use only moves that reach their destination, so they hold with rigid moves.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- Uniform impossibility over the exact team of the source (reviewed, 21 Nov
-- 2026): [Aliberti2025Defected] Theorem 2 (no deterministic algorithm solves distinct gathering under the distance-based (4,2)-defected model from any initial configuration): the class of the starts at four distinct points; the adversary chooses the start.
def obligation_lb_Aliberti2025Defected_defected_distance_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_defected_distance_ssync) : Prop :=
  QuestionOnT M (fun w => M.size w = 4) (Bound.exact 4) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Distance-based defected view, SSYNC" is impossible.  Oblivious robots cannot do it for $n = 4$, $K = 2$; lights have not been studied with defected views. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
-- Uniform impossibility over the exact team of the source (reviewed, 21 Nov
-- 2026): [Aliberti2025Defected] Theorem 2 (no deterministic algorithm solves distinct gathering under the distance-based (4,2)-defected model from any initial configuration): the class of the starts at four distinct points; the adversary chooses the start.
def obligation_optimal_colours_defected_distance_ssync (M : Model) (hassumptions : M.assumptions = assumptions_defected_distance_ssync) : Prop :=
  QuestionOnT M (fun w => M.size w = 4) (Bound.exact 4) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Distance-based defected view, SSYNC" is unknown.  Impossible for $(n,K)=(4,2)$ ([Aliberti2025Defected], Theorem 2) and $(3,1)$ (inherited from [Kim2023Gathering], Theorem 18); open for every other $n$ and $K$, and no algorithm is known. Corollary 1 of [Aliberti2025Defected] claims impossibility for every $n$ and $K$ without a proof.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Can $n$ robots gather under SSYNC in the distance-based or the adversarial defected view for any $K \\le n-2$? Corollary 1 of [Aliberti2025Defected] says no, by an argument of one sentence.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Which extra capability (chirality, one common axis, lights) makes gathering possible under SSYNC with defected views? With one common axis and views over points, [Shukla2026Gathering] gather even under ASYNC (a preprint).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end defected_distance_ssync

end gathering

end Claims
