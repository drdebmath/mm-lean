module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `mobility_async` of the family `mutual-visibility`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MutualVisibility.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace mutual_visibility
-- The survey's problem `mutual-visibility`: Mutual visibility
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section mobility_async
-- Variant "Lights, mobility faults, ASYNC, rigid".

/-- The variant's assumptions, as the survey records them: body = point, faults = mobility, memory = lights, movement = rigid, visibility = unlimited. -/
def assumptions_mobility_async : Assumptions :=
  [("body", "point"), ("faults", "mobility"), ("memory", "lights"), ("movement", "rigid"), ("visibility", "unlimited")]

/-- **Survey result [Pramanick2026Mutual]** (role "best"), on the variant "Lights, mobility faults, ASYNC, rigid", under the assumptions body = point, faults = mobility, memory = lights, movement = rigid, visibility = unlimited: - agents, 35 colours, memory -, time O(n).  Conditions the survey records for this result: any $f < n$ mobility faults, $f$ and $n$ unknown; a faulty robot's light keeps working: the fault stops only its movement; rigid moves, implicit: the Move phase takes a robot \"straight to its destination\" and a robot that has not reached its target concludes that it is faulty; initial configurations other than the impossible ones, and other than a linear innermost convex layer with an odd number of robots whose central robot is faulty and equidistant from its two neighbours on the layer.  Introductory and current best (Theorem 1): $O(n)$ epochs (their $N$ is $n$ here), $O(1)$ colours, 35 by Section 1, collision-free, and no robot leaves the convex hull of the initial configuration. The algorithm first colours the innermost convex layer of the initial configuration and then moves the corner robots of the outer layers onto it, one at a time, or, when that layer is a segment, onto two half-ellipses whose major axis lies on it. Theorem 1 is stated without proof in this version. -/
def obligation_Pramanick2026Mutual_mobility_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_mobility_async) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 35)) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey lower bound [DiLuna2017Mutual]** on the measure `colours`: at least 2.  Bottleneck: memory.   -/
-- The precondition: fault-free bound (no robot faulty): one colour does not suffice when $n$ is unknown and robots must terminate (Section 7 of [DiLuna2017Mutual]).
-- Uniform lower bound: no program with one colour solves every admitted
-- instance; the per-instance `Needs` of the generator is not the survey's claim.
def obligation_lb_DiLuna2017Mutual_mobility_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_mobility_async) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `colours` of the variant "Lights, mobility faults, ASYNC, rigid" is tight.  $\\Theta(1)$: between 2 and 35 colours.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Lights, mobility faults, ASYNC, rigid" is unknown.  $O(n)$ epochs; no lower bound beyond the trivial one.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Lower bounds on the time and on the number of colours for mutual visibility with mobility faults in ASYNC without axis agreement [Pramanick2026Mutual].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Is mutual visibility solvable when the innermost convex layer is a segment with an odd number of robots whose central robot is faulty and equidistant from its two neighbours, a configuration that the algorithm of [Pramanick2026Mutual] excludes without proving it impossible?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: The same with non-rigid moves.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end mobility_async

end mutual_visibility

end Claims
