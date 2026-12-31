module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `no_direction` of the family `uniform-deployment-myopic`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/UniformDeploymentMyopic.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace uniform_deployment_myopic
-- The survey's problem `uniform-deployment-myopic`: Uniform deployment of myopic luminous robots
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section no_direction
-- Variant "No common sense of direction".

/-- The variant's assumptions, as the survey records them: chirality = none, direction = undirected, dynamics = static, faults = none, scheduler = fsync, termination = quiescent, topology = ring. -/
def assumptions_no_direction : Assumptions :=
  [("chirality", "none"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("scheduler", "fsync"), ("termination", "quiescent"), ("topology", "ring")]

/-- **Survey lower bound [Shibata2026Myopic]** on the measure `colours`: at least \\text{impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: Theorem 1; the proof is omitted, and the paper says it follows the proof of Elor and Bruckstein for myopic oblivious robots.
-- The precondition: a start that is not evenly spread in which every robot takes the same snapshot, so the gaps never change or only oscillate (the paper's outline).
-- The precondition: holds even under FSYNC, with unbounded visibility and any number of colours.
-- The precondition: the paper says uniform deployment; read here as quiescent, the weaker goal, since explicit termination is a separate impossibility (Theorem 3).
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Shibata2026Myopic_no_direction_0 (M : Model) (hassumptions : M.assumptions = assumptions_no_direction) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "No common sense of direction" is impossible.  No number of colours suffices (Theorem 1). -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_colours_no_direction (M : Model) (hassumptions : M.assumptions = assumptions_no_direction) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `visibility` of the variant "No common sense of direction" is impossible.  No visibility range suffices (Theorem 1). -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_visibility_no_direction (M : Model) (hassumptions : M.assumptions = assumptions_no_direction) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

-- **Open question of the survey**: Does the impossibility without a common sense of direction still hold for robots with distinct identifiers or robots that know $n$? Posed in [Shibata2026Myopic].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end no_direction

end uniform_deployment_myopic

end Claims
