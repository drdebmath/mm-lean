module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `oriented` of the family `ring-deployment`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/RingDeployment.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace ring_deployment
-- The survey's problem `ring-deployment`: Uniform deployment on a ring
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section oriented
-- Variant "Oriented ring, asynchronous, oblivious".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = chirality, opacity = transparent, visibility = unlimited. -/
def assumptions_oriented : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "chirality"), ("opacity", "transparent"), ("visibility", "unlimited")]

/-- **Survey result [Flocchini2008Deployment]** (role "best"), on the variant "Oriented ring, asynchronous, oblivious", under the assumptions body = point, faults = none, frames = chirality, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $d$ known for exact deployment.  Introductory and current best; $\\varepsilon$-approximate deployment without knowing $d$. -/
def obligation_Flocchini2008Deployment_oriented_0 (M : Model) (hassumptions : M.assumptions = assumptions_oriented) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Flocchini2008Deployment]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.  
-- The precondition: exact deployment without orientation, even semi-synchronous.
-- Not stated (reviewed lower bound, hub task 120): the precondition is the UNORIENTED ring.
-- [Flocchini2008Deployment] Theorem 1, p. 71: exact deployment is impossible without
-- orientation, even semi-synchronous (oblivious robots, n even).  The variant `oriented`
-- has a common orientation, so the record's precondition is not a value of the variant and
-- a proposition over `model_oriented` would state the wrong theorem.  Theorem 1 is proved
-- in the paper's own model: `UnorientedBridge.flocchini2008_theorem1` (even n, oblivious
-- robots).  Persistent memory and odd n are not stated.  The former generated name is kept
-- by `Proofs.question_fails_on_legacy_oriented` for the legacy model.

/-- **Survey optimality**: the measure `colours` of the variant "Oriented ring, asynchronous, oblivious" is tight.  No colours. -/
def obligation_optimal_colours_oriented (M : Model) (hassumptions : M.assumptions = assumptions_oriented) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Oriented ring, asynchronous, oblivious" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is knowledge of $d$ necessary for exact deployment on an oriented ring? Which capabilities allow asynchronous exact deployment on unoriented rings? [Flocchini2008Deployment]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end oriented

end ring_deployment

end Claims
