module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `explicit_termination` of the family `uniform-deployment-myopic`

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

section explicit_termination
-- Variant "Explicit termination".

/-- The variant's assumptions, as the survey records them: chirality = common, direction = undirected, dynamics = static, faults = none, scheduler = fsync, termination = explicit, topology = ring. -/
def assumptions_explicit_termination : Assumptions :=
  [("chirality", "common"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("scheduler", "fsync"), ("termination", "explicit"), ("topology", "ring")]

/-- **Survey lower bound [Shibata2026Myopic]** on the measure `colours`: at least \\text{impossible}.  Bottleneck: deciding when to stop.   -/
-- The precondition: Theorem 3; only an outline of the proof is given.
-- The precondition: first run: $k$ robots evenly spread on a ring whose $n$ is a multiple of $k$; second run: $k'$ robots on a ring of $3k' \\cdot n/k$ nodes, almost all gaps $n/k$; some adjacent robots of the second run act as in the first run and terminate $n/k$ edges apart instead of $3n/k$.
-- The precondition: robots know neither $n$ nor $k$.
-- The precondition: holds even under FSYNC, with a common sense of direction, unbounded visibility and any number of colours.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Shibata2026Myopic_explicit_termination_0 (M : Model) (hassumptions : M.assumptions = assumptions_explicit_termination) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Explicit termination" is impossible.  No number of colours suffices (Theorem 3). -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_colours_explicit_termination (M : Model) (hassumptions : M.assumptions = assumptions_explicit_termination) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `visibility` of the variant "Explicit termination" is impossible.  No visibility range suffices (Theorem 3). -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_visibility_explicit_termination (M : Model) (hassumptions : M.assumptions = assumptions_explicit_termination) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

-- **Open question of the survey**: Can robots that know $n$, or that have distinct identifiers, reach uniform deployment with explicit termination? Posed in [Shibata2026Myopic] as the question whether the impossibilities hold for such robots.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end explicit_termination

end uniform_deployment_myopic

end Claims
